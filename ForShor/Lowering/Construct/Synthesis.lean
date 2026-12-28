import ForShor.Lowering.Construct.Basic
import ForShor.Lowering.Construct.MeasuredX
import ForShor.Lowering.Tree.ChannelPhase

/-!
# Constructions: rotation synthesis (Clifford+T words)

Part A: the word language and its exact costs.
-/

namespace ForShor.Lowering.Construct.Synthesis

open Shor Shor.VE2 ForShor.Lowering.Tree

/-! ## The one-qubit Clifford+T word language -/

/-- A letter of the single-qubit Clifford+T alphabet. `W` is the global phase `ω = e^{iπ/4}`:
it carries no `LowGate` (the machine has no global-phase gate) and is tracked separately. -/
inductive Letter
  | H | S | Sdag | T | Tdag | X | Z | W
  deriving DecidableEq, Repr, Inhabited

/-- A word, in chronological order: `w[0]` is applied first. -/
abbrev Word := List Letter

namespace Letter

/-- The `LowGate` of one letter on qubit `q`. Rotations are `LowGate.Phase q a` with `a` in
units of `π`: `T = 1/4`, `S = 1/2`, `Z = 1`. -/
def low (q : ℕ) : Letter → LowGate
  | .H => .H q
  | .S => .Phase q (1/2)
  | .Sdag => .Phase q (-1/2)
  | .T => .Phase q (1/4)
  | .Tdag => .Phase q (-1/4)
  | .X => .X q
  | .Z => .Phase q 1
  | .W => .id

/-- Is the letter a `T` or `T†`? -/
def isT : Letter → Bool
  | .T | .Tdag => true
  | _ => false

/-- Is the letter the tracked global phase `ω`? -/
def isW : Letter → Bool
  | .W => true
  | _ => false

/-- The global-phase exponent of one letter: `1` for `W`, `0` otherwise. -/
def wPow : Letter → ℕ
  | .W => 1
  | _ => 0

/-- Is the letter a Hadamard? -/
def isH : Letter → Bool
  | .H => true
  | _ => false

/-- Is the letter a Pauli `X`? -/
def isX : Letter → Bool
  | .X => true
  | _ => false

/-- Is the letter lowered to a `Phase`? -/
def isPhase : Letter → Bool
  | .S | .Sdag | .T | .Tdag | .Z => true
  | _ => false

/-- The rotation angle of a letter, in units of `π`, when it lowers to a `Phase`. -/
def angle? : Letter → Option ℚ
  | .S => some (1/2)
  | .Sdag => some (-1/2)
  | .T => some (1/4)
  | .Tdag => some (-1/4)
  | .Z => some 1
  | _ => none

end Letter

/-- The lowering of a word on qubit `q`, first letter first. -/
def lowerWord (q : ℕ) : Word → LowGate
  | [] => .id
  | x :: xs => .seq (x.low q) (lowerWord q xs)

/-- The T count of a word: its number of `T` and `T†` letters. -/
def tCount (w : Word) : ℕ := w.countP Letter.isT

/-- The tracked global phase of a word, as a multiple of `π/4`: its number of `W` letters. -/
def wCount (w : Word) : ℕ := w.countP Letter.isW

/-- Is `a` (in units of `π`) an odd multiple of `π/4`, i.e. a genuine `T`-angle? -/
def isOddQuarter (a : ℚ) : Bool := (4 * a).den == 1 && ((4 * a).num % 2 != 0)

@[simp] theorem lowerWord_nil (q : ℕ) : lowerWord q [] = .id := rfl

@[simp] theorem lowerWord_cons (q : ℕ) (x : Letter) (xs : Word) :
    lowerWord q (x :: xs) = .seq (x.low q) (lowerWord q xs) := rfl

/-! ## Exact cost of a word -/

/-- The rotation angles of a lowered word are exactly the angles of its `Phase` letters. -/
theorem rotationAngles_lowerWord (q : ℕ) (w : Word) :
    rotationAngles (lowerWord q w) = (w.filterMap Letter.angle? : List ℚ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    show rotationAngles (x.low q) + rotationAngles (lowerWord q xs) = _
    rw [ih]
    cases x <;> simp [Letter.low, Letter.angle?, rotationAngles, List.filterMap_cons]

/-- **Exact T count.** The number of odd-quarter angles among the rotation angles of the
lowered word is the word's `T` count. -/
theorem tCount_eq_countP_rotationAngles (q : ℕ) (w : Word) :
    (rotationAngles (lowerWord q w)).countP (fun a => isOddQuarter a = true) = tCount w := by
  have e14 : isOddQuarter (1/4 : ℚ) = true := by norm_num [isOddQuarter]
  have em14 : isOddQuarter (-1/4 : ℚ) = true := by norm_num [isOddQuarter]
  have e12 : isOddQuarter (1/2 : ℚ) = false := by norm_num [isOddQuarter]
  have em12 : isOddQuarter (-1/2 : ℚ) = false := by norm_num [isOddQuarter]
  have e1 : isOddQuarter (1 : ℚ) = false := by norm_num [isOddQuarter]
  have hs : ∀ a : ℚ, ({a} : Multiset ℚ).countP (fun c => isOddQuarter c = true)
      = if isOddQuarter a = true then 1 else 0 := by
    intro a
    rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, Nat.zero_add]
  have ht : ∀ (y : Letter) (ys : Word),
      tCount (y :: ys) = tCount ys + (if y.isT = true then 1 else 0) := by
    intro y ys; cases y <;> simp [tCount, List.countP_cons, Letter.isT]
  have key : ∀ y : Letter,
      (rotationAngles (y.low q)).countP (fun a => isOddQuarter a = true)
        = (if y.isT = true then 1 else 0) := by
    intro y
    cases y
    case H => rfl
    case X => rfl
    case W => rfl
    case S =>
      show ({(1/2 : ℚ)} : Multiset ℚ).countP _ = _
      rw [hs, if_neg (by rw [e12]; exact Bool.false_ne_true)]; rfl
    case Sdag =>
      show ({(-1/2 : ℚ)} : Multiset ℚ).countP _ = _
      rw [hs, if_neg (by rw [em12]; exact Bool.false_ne_true)]; rfl
    case Z =>
      show ({(1 : ℚ)} : Multiset ℚ).countP _ = _
      rw [hs, if_neg (by rw [e1]; exact Bool.false_ne_true)]; rfl
    case T =>
      show ({(1/4 : ℚ)} : Multiset ℚ).countP _ = _
      rw [hs, if_pos e14]; rfl
    case Tdag =>
      show ({(-1/4 : ℚ)} : Multiset ℚ).countP _ = _
      rw [hs, if_pos em14]; rfl
  induction w with
  | nil => rfl
  | cons x xs ih =>
    show (rotationAngles (x.low q) + rotationAngles (lowerWord q xs)).countP _ = _
    rw [Multiset.countP_add, key, ih, ht]
    exact Nat.add_comm _ _

/-- **Exact gate resources of a word**: Hadamards, `X`s and rotations, no Toffoli, no CNOT,
no clean scratch, under every resource model. -/
theorem resources_lowerWord (M : LowGateResourceModel) (q : ℕ) (w : Word) :
    LowGate.resources M (lowerWord q w) =
      { h := w.countP Letter.isH, x := w.countP Letter.isX,
        rz := w.countP Letter.isPhase } := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    show GateResources.seq (LowGate.resources M (x.low q)) (LowGate.resources M (lowerWord q xs))
      = _
    rw [ih]
    cases x <;>
      simp [Letter.low, LowGate.resources, GateResources.seq, Letter.isH, Letter.isX,
        Letter.isPhase, List.countP_cons] <;> omega

/-- **A word has no Toffoli**, under every negation method. -/
theorem toffoliCount_lowerWord (m : NegationMethod) (q : ℕ) (w : Word) :
    toffoliCount m (.unitary (lowerWord q w)) = 0 := by
  simp [toffoliCount, resourcesM, resources_lowerWord]

/-! ## Peak and well-formedness: a word touches one qubit -/

theorem usedQubits_low (q : ℕ) (x : Letter) : LowGate.usedQubits (x.low q) ⊆ {q} := by
  cases x <;> simp [Letter.low, LowGate.usedQubits]

theorem after_lowerWord (q : ℕ) (w : Word) (L : Finset ℕ) (hq : q ∈ L) :
    QubitCount.after (lowerWord q w) true L = L := by
  induction w generalizing L with
  | nil => rfl
  | cons x xs ih =>
    show QubitCount.after (lowerWord q xs) true (QubitCount.after (x.low q) true L) = L
    have h : QubitCount.after (x.low q) true L = L := by
      cases x <;>
        simp [Letter.low, QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
          Finset.singleton_subset_iff, hq]
    rw [h]; exact ih L hq

theorem peakQubitsFor_lowerWord (m : NegationMethod) (q : ℕ) (w : Word) (L : Finset ℕ)
    (hq : q ∈ L) : LowGate.peakQubitsFor m (lowerWord q w) L = L.card := by
  unfold LowGate.peakQubitsFor
  induction w generalizing L with
  | nil => rfl
  | cons x xs ih =>
    show max (QubitCount.peak _ (x.low q) true L)
        (QubitCount.peak _ (lowerWord q xs) true (QubitCount.after (x.low q) true L)) = L.card
    have ha : QubitCount.after (x.low q) true L = L := by
      cases x <;>
        simp [Letter.low, QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
          Finset.singleton_subset_iff, hq]
    have hp : QubitCount.peak (QubitCount.scratchFor m) (x.low q) true L = L.card := by
      cases x <;>
        simp [Letter.low, QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor,
          LowGate.resources, Finset.union_eq_left, Finset.singleton_subset_iff, hq]
    rw [ha, hp, ih L hq, max_self]

theorem wellFormed_lowerWord (q : ℕ) (w : Word) (L : Finset ℕ) (hq : q ∈ L) :
    QubitCount.WellFormed (lowerWord q w) true L := by
  induction w generalizing L with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ?_⟩
    · cases x <;>
        simp [Letter.low, QubitCount.WellFormed, LowGate.usedQubits,
          Finset.singleton_subset_iff, hq]
    · have ha : QubitCount.after (x.low q) true L = L := by
        cases x <;>
          simp [Letter.low, QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
            Finset.singleton_subset_iff, hq]
      rw [ha]; exact ih L hq

/-! ## The exact ring ℤ[ω] -/

/-- `ω = e^{iπ/4}`, the primitive eighth root of unity the ring is built on. -/
noncomputable def omegaC : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

theorem omegaC_pow_four : omegaC ^ 4 = -1 := by
  have h : omegaC ^ 4 = Complex.exp ((4 : ℕ) * ((Real.pi / 4 : ℝ) * Complex.I)) := by
    rw [Complex.exp_nat_mul, omegaC]
  rw [h]
  have : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- An element of `ℤ[ω]`: `c0 + c1 ω + c2 ω² + c3 ω³`. -/
structure ZOm where
  c0 : ℤ := 0
  c1 : ℤ := 0
  c2 : ℤ := 0
  c3 : ℤ := 0
  deriving DecidableEq, Repr, Inhabited

namespace ZOm

instance : Zero ZOm := ⟨{}⟩
instance : One ZOm := ⟨{ c0 := 1 }⟩

/-- `ω` itself. -/
def om : ZOm := { c1 := 1 }

instance : Add ZOm := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg ZOm := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩

/-- Multiplication, reducing with `ω⁴ = -1`. -/
instance : Mul ZOm := ⟨fun x y =>
  ⟨x.c0 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2),
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩⟩

/-- The complex value of a ring element. -/
noncomputable def toC (z : ZOm) : ℂ :=
  (z.c0 : ℂ) + (z.c1 : ℂ) * omegaC + (z.c2 : ℂ) * omegaC ^ 2 + (z.c3 : ℂ) * omegaC ^ 3

@[simp] theorem toC_zero : toC 0 = 0 := by
  show ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omegaC + ((0 : ℤ) : ℂ) * omegaC ^ 2
      + ((0 : ℤ) : ℂ) * omegaC ^ 3 = 0
  push_cast; ring

@[simp] theorem toC_one : toC 1 = 1 := by
  show ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omegaC + ((0 : ℤ) : ℂ) * omegaC ^ 2
      + ((0 : ℤ) : ℂ) * omegaC ^ 3 = 1
  push_cast; ring

@[simp] theorem toC_om : toC om = omegaC := by
  show ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * omegaC + ((0 : ℤ) : ℂ) * omegaC ^ 2
      + ((0 : ℤ) : ℂ) * omegaC ^ 3 = omegaC
  push_cast; ring

theorem toC_add (x y : ZOm) : toC (x + y) = toC x + toC y := by
  show ((x.c0 + y.c0 : ℤ) : ℂ) + ((x.c1 + y.c1 : ℤ) : ℂ) * omegaC
      + ((x.c2 + y.c2 : ℤ) : ℂ) * omegaC ^ 2 + ((x.c3 + y.c3 : ℤ) : ℂ) * omegaC ^ 3 = _
  simp only [toC]; push_cast; ring

theorem toC_neg (x : ZOm) : toC (-x) = -toC x := by
  show ((-x.c0 : ℤ) : ℂ) + ((-x.c1 : ℤ) : ℂ) * omegaC + ((-x.c2 : ℤ) : ℂ) * omegaC ^ 2
      + ((-x.c3 : ℤ) : ℂ) * omegaC ^ 3 = _
  simp only [toC]; push_cast; ring

theorem toC_mul (x y : ZOm) : toC (x * y) = toC x * toC y := by
  have h4 := omegaC_pow_four
  show ((x.c0 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) : ℤ) : ℂ)
      + ((x.c0 * y.c1 + x.c1 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2) : ℤ) : ℂ) * omegaC
      + ((x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3 : ℤ) : ℂ) * omegaC ^ 2
      + ((x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 : ℤ) : ℂ) * omegaC ^ 3 = _
  simp only [toC]
  push_cast
  linear_combination
    (-((x.c1 : ℂ) * (y.c3 : ℂ) + (x.c2 : ℂ) * (y.c2 : ℂ) + (x.c3 : ℂ) * (y.c1 : ℂ))
      - ((x.c2 : ℂ) * (y.c3 : ℂ) + (x.c3 : ℂ) * (y.c2 : ℂ)) * omegaC
      - (x.c3 : ℂ) * (y.c3 : ℂ) * omegaC ^ 2) * h4

end ZOm

/-- A 2×2 matrix over `ℤ[ω]`, rows `(a b)` and `(c d)`. -/
structure Mat where
  a : ZOm := 0
  b : ZOm := 0
  c : ZOm := 0
  d : ZOm := 0
  deriving DecidableEq, Repr, Inhabited

namespace Mat

def id : Mat := { a := 1, d := 1 }

def mul (A B : Mat) : Mat :=
  { a := A.a * B.a + A.b * B.c, b := A.a * B.b + A.b * B.d,
    c := A.c * B.a + A.d * B.c, d := A.c * B.b + A.d * B.d }

end Mat

/-- A matrix over `ℤ[1/√2, i]`: the exact matrix `m` divided by `(√2)^k`. -/
structure DMat where
  m : Mat
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

namespace DMat

def id : DMat := ⟨Mat.id, 0⟩

def mul (A B : DMat) : DMat := ⟨A.m.mul B.m, A.k + B.k⟩

/-- The complex entries. -/
noncomputable def ea (A : DMat) : ℂ := A.m.a.toC / (Real.sqrt 2 : ℂ) ^ A.k
noncomputable def eb (A : DMat) : ℂ := A.m.b.toC / (Real.sqrt 2 : ℂ) ^ A.k
noncomputable def ec (A : DMat) : ℂ := A.m.c.toC / (Real.sqrt 2 : ℂ) ^ A.k
noncomputable def ed (A : DMat) : ℂ := A.m.d.toC / (Real.sqrt 2 : ℂ) ^ A.k

end DMat

/-! ## Letter matrices and the exact matrix of a word -/

/-- The exact matrix of one letter, over `ℤ[1/√2, i]`. `W` is `ω · I`. -/
def Letter.mat : Letter → DMat
  | .H => ⟨{ a := 1, b := 1, c := 1, d := -1 }, 1⟩
  | .S => ⟨{ a := 1, d := ZOm.om * ZOm.om }, 0⟩
  | .Sdag => ⟨{ a := 1, d := -(ZOm.om * ZOm.om) }, 0⟩
  | .T => ⟨{ a := 1, d := ZOm.om }, 0⟩
  | .Tdag => ⟨{ a := 1, d := -(ZOm.om * ZOm.om * ZOm.om) }, 0⟩
  | .X => ⟨{ b := 1, c := 1 }, 0⟩
  | .Z => ⟨{ a := 1, d := -1 }, 0⟩
  | .W => ⟨{ a := ZOm.om, d := ZOm.om }, 0⟩

/-- **The exact matrix of a word**, in the chronological reading `U = G_{n-1} ⋯ G_1 G_0`
(`w[0]` is applied first). Global-phase letters are included, so `wordMat w` is
`ω^{wCount w}` times the unitary the lowered circuit realises. -/
def wordMat : Word → DMat
  | [] => DMat.id
  | x :: xs => (wordMat xs).mul x.mat

/-- The action of an exact matrix on a column vector. -/
noncomputable def act (A : DMat) (α β : ℂ) : ℂ × ℂ :=
  (A.ea * α + A.eb * β, A.ec * α + A.ed * β)

theorem sqrt2C_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simpa using (ne_of_gt h)

@[simp] theorem act_id (α β : ℂ) : act DMat.id α β = (α, β) := by
  simp [act, DMat.id, DMat.ea, DMat.eb, DMat.ec, DMat.ed, Mat.id]

/-- The action of a product is the composite action. -/
theorem act_mul (A B : DMat) (α β : ℂ) :
    act (A.mul B) α β = act A (act B α β).1 (act B α β).2 := by
  have hs := sqrt2C_ne_zero
  have hA : ((Real.sqrt 2 : ℂ)) ^ (A.k + B.k)
      = (Real.sqrt 2 : ℂ) ^ A.k * (Real.sqrt 2 : ℂ) ^ B.k := pow_add _ _ _
  have hA' : ((Real.sqrt 2 : ℂ)) ^ A.k ≠ 0 := pow_ne_zero _ hs
  have hB' : ((Real.sqrt 2 : ℂ)) ^ B.k ≠ 0 := pow_ne_zero _ hs
  simp only [act, DMat.mul, DMat.ea, DMat.eb, DMat.ec, DMat.ed, Mat.mul, ZOm.toC_add,
    ZOm.toC_mul, hA, Prod.mk.injEq]
  constructor <;> (field_simp; ring)

/-! ### `ω` arithmetic -/

theorem omegaC_pow_eq (n : ℕ) :
    omegaC ^ n = Complex.exp ((n : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.exp_nat_mul, omegaC]

theorem omegaC_ne_zero : omegaC ≠ 0 := Complex.exp_ne_zero _

theorem omegaC_inv : omegaC⁻¹ = -omegaC ^ 3 := by
  have h4 := omegaC_pow_four
  have : omegaC * (-omegaC ^ 3) = 1 := by
    have : omegaC * (-omegaC ^ 3) = -(omegaC ^ 4) := by ring
    rw [this, h4]; ring
  exact inv_eq_of_mul_eq_one_right this

theorem omegaC_sq_inv : (omegaC ^ 2)⁻¹ = -omegaC ^ 2 := by
  have h4 := omegaC_pow_four
  have : omegaC ^ 2 * (-omegaC ^ 2) = 1 := by
    have h : omegaC ^ 2 * (-omegaC ^ 2) = -(omegaC ^ 4) := by ring
    rw [h, h4]; ring
  exact inv_eq_of_mul_eq_one_right this

/-- The phase factor of the angle `a · π` as a power of `ω`, for `a = m/4`. -/
theorem exp_angle_eq_pow (m : ℕ) (a : ℚ) (h : (a : ℝ) * Real.pi = (m : ℝ) * (Real.pi / 4)) :
    Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) = omegaC ^ m := by
  rw [omegaC_pow_eq]
  congr 1
  unfold Angle.toReal
  rw [h]
  push_cast
  ring

theorem exp_angle_neg (a : ℚ) :
    Complex.exp (((Angle.toReal (-a) : ℝ) : ℂ) * Complex.I)
      = (Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg]
  congr 1
  unfold Angle.toReal
  push_cast
  ring

theorem exp_quarter : Complex.exp (((Angle.toReal (1/4 : ℚ) : ℝ) : ℂ) * Complex.I) = omegaC := by
  have := exp_angle_eq_pow 1 (1/4 : ℚ) (by push_cast; ring)
  simpa using this

theorem exp_half : Complex.exp (((Angle.toReal (1/2 : ℚ) : ℝ) : ℂ) * Complex.I) = omegaC ^ 2 :=
  exp_angle_eq_pow 2 (1/2 : ℚ) (by push_cast; ring)

theorem exp_one : Complex.exp (((Angle.toReal (1 : ℚ) : ℝ) : ℂ) * Complex.I) = -1 := by
  have h := exp_angle_eq_pow 4 (1 : ℚ) (by push_cast; ring)
  rw [h, omegaC_pow_four]

theorem exp_neg_quarter :
    Complex.exp (((Angle.toReal (-1/4 : ℚ) : ℝ) : ℂ) * Complex.I) = -omegaC ^ 3 := by
  have h : ((-1/4 : ℚ)) = -(1/4 : ℚ) := by norm_num
  rw [h, exp_angle_neg, exp_quarter, omegaC_inv]

theorem exp_neg_half :
    Complex.exp (((Angle.toReal (-1/2 : ℚ) : ℝ) : ℂ) * Complex.I) = -omegaC ^ 2 := by
  have h : ((-1/2 : ℚ)) = -(1/2 : ℚ) := by norm_num
  rw [h, exp_angle_neg, exp_half, omegaC_sq_inv]

/-! ### The action of each letter -/

theorem act_H (α β : ℂ) :
    act Letter.H.mat α β
      = ((α + β) / (Real.sqrt 2 : ℂ), (α - β) / (Real.sqrt 2 : ℂ)) := by
  have hs := sqrt2C_ne_zero
  simp only [act, Letter.mat, DMat.ea, DMat.eb, DMat.ec, DMat.ed, Prod.mk.injEq]
  rw [ZOm.toC_one]
  constructor
  · field_simp
  · have : ((-1 : ZOm)).toC = -1 := by rw [← ZOm.toC_one]; exact ZOm.toC_neg 1
    rw [this]; field_simp; ring

theorem act_X (α β : ℂ) : act Letter.X.mat α β = (β, α) := by
  simp [act, Letter.mat, DMat.ea, DMat.eb, DMat.ec, DMat.ed]

theorem act_diag (z : ZOm) (α β : ℂ) :
    act ⟨{ a := 1, d := z }, 0⟩ α β = (α, z.toC * β) := by
  simp [act, DMat.ea, DMat.eb, DMat.ec, DMat.ed]

theorem act_W (α β : ℂ) : act Letter.W.mat α β = (omegaC * α, omegaC * β) := by
  simp [act, Letter.mat, DMat.ea, DMat.eb, DMat.ec, DMat.ed]

/-! ## The semantic bridge -/

section Bridge

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Writing a bit value into qubit `q`. -/
def wr (q v : ℕ) (b : qs.Basis) : qs.Basis := RegEncoding.writeNat (qubitReg q) v b

theorem wr_def (q v : ℕ) (b : qs.Basis) :
    wr q v b = RegEncoding.writeNat (qubitReg q) v b := rfl

theorem bit_wr_ne (q v p : ℕ) (b : qs.Basis) (h : p ≠ q) :
    RegEncoding.bit p (wr q v b) = RegEncoding.bit p b := by
  have hq : p ∉ (qubitReg q).qubits := by simpa [qubitReg, Reg.singleton] using h
  exact RegEncoding.bit_writeNat_out _ _ _ _ hq

@[simp] theorem bit_wr_zero (q : ℕ) (b : qs.Basis) : RegEncoding.bit q (wr q 0 b) = false :=
  LowerGateClass.bit_writeNat_qubitReg_zero q b

@[simp] theorem bit_wr_one (q : ℕ) (b : qs.Basis) : RegEncoding.bit q (wr q 1 b) = true :=
  LowerGateClass.bit_writeNat_qubitReg_one q b

@[simp] theorem wr_wr_zero (q v : ℕ) (b : qs.Basis) : wr q 0 (wr q v b) = wr q 0 b := by
  refine RegEncoding.basis_ext _ _ (fun p => ?_)
  by_cases hp : p = q
  · subst hp; simp
  · rw [bit_wr_ne _ _ _ _ hp, bit_wr_ne _ _ _ _ hp, bit_wr_ne _ _ _ _ hp]

@[simp] theorem wr_wr_one (q v : ℕ) (b : qs.Basis) : wr q 1 (wr q v b) = wr q 1 b := by
  refine RegEncoding.basis_ext _ _ (fun p => ?_)
  by_cases hp : p = q
  · subst hp; simp
  · rw [bit_wr_ne _ _ _ _ hp, bit_wr_ne _ _ _ _ hp, bit_wr_ne _ _ _ _ hp]

theorem wr_bit_self (q : ℕ) (b : qs.Basis) :
    wr q (if RegEncoding.bit q b then 1 else 0) b = b := by
  refine RegEncoding.basis_ext _ _ (fun p => ?_)
  by_cases hp : p = q
  · subst hp; cases h : RegEncoding.bit p b <;> simp [h]
  · rw [bit_wr_ne _ _ _ _ hp]

/-- A one-qubit superposition on the computational basis of qubit `q`, with every other
qubit fixed by `b`. -/
noncomputable def ketComb (q : ℕ) (b : qs.Basis) (α β : ℂ) : qs.State :=
  α • qs.ket (wr q 0 b) + β • qs.ket (wr q 1 b)

theorem ket_eq_ketComb (q : ℕ) (b : qs.Basis) :
    qs.ket b = ketComb q b (if RegEncoding.bit q b then 0 else 1)
      (if RegEncoding.bit q b then 1 else 0) := by
  cases h : RegEncoding.bit q b
  · have hb : wr q 0 b = b := by
      have hh := wr_bit_self q b; rwa [h, if_neg Bool.false_ne_true] at hh
    simp [ketComb, h, hb]
  · have hb : wr q 1 b = b := by
      have hh := wr_bit_self q b; rwa [h, if_pos rfl] at hh
    simp [ketComb, h, hb]

/-- **One letter acts on a one-qubit superposition as its exact matrix**, up to the tracked
global phase (`W` contributes one factor `ω`). -/
theorem evalL_letter_ketComb (q : ℕ) (x : Letter) (b : qs.Basis) (α β : ℂ) :
    (omegaC ^ x.wPow) • LowerGateClass.evalL (x.low q) (ketComb q b α β)
      = ketComb q b (act x.mat α β).1 (act x.mat α β).2 := by
  have hadd : ∀ (g : LowGate),
      LowerGateClass.evalL (qs := qs) g (ketComb q b α β)
        = α • LowerGateClass.evalL (qs := qs) g (qs.ket (wr q 0 b))
          + β • LowerGateClass.evalL (qs := qs) g (qs.ket (wr q 1 b)) := by
    intro g
    rw [ketComb, LowerGateClass.evalL_add, LowerGateClass.evalL_smul,
      LowerGateClass.evalL_smul]
  have hph : ∀ (a : ℚ) (c : ℂ),
      Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) = c →
      LowerGateClass.evalL (qs := qs) (LowGate.Phase q a) (ketComb q b α β)
        = ketComb q b α (c * β) := by
    intro a c hc
    rw [hadd]
    rw [LowerGateClass.evalL_Phase_ket, LowerGateClass.evalL_Phase_ket]
    simp only [bit_wr_zero, bit_wr_one, Bool.false_eq_true, ite_false, ite_true, hc]
    rw [ketComb, smul_smul, mul_comm β c]
  cases x
  case H =>
    have h0 := LowerGateClass.evalL_H_ket (qs := qs) q (wr q 0 b)
    have h1 := LowerGateClass.evalL_H_ket (qs := qs) q (wr q 1 b)
    simp only [bit_wr_zero, bit_wr_one, Bool.false_eq_true, ite_false, ite_true, ← wr_def,
      wr_wr_zero, wr_wr_one] at h0 h1
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hadd, h0, h1, act_H, ketComb]
    have hs := sqrt2C_ne_zero
    match_scalars <;> field_simp <;> ring
  case S =>
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hph (1/2 : ℚ) (omegaC ^ 2) exp_half, Letter.mat, act_diag]
    simp [ZOm.toC_mul, sq]
  case Sdag =>
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hph (-1/2 : ℚ) (-omegaC ^ 2) exp_neg_half, Letter.mat, act_diag]
    simp [ZOm.toC_neg, ZOm.toC_mul, sq]
  case T =>
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hph (1/4 : ℚ) omegaC exp_quarter, Letter.mat, act_diag, ZOm.toC_om]
  case Tdag =>
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hph (-1/4 : ℚ) (-omegaC ^ 3) exp_neg_quarter, Letter.mat, act_diag]
    simp [ZOm.toC_neg, ZOm.toC_mul, pow_succ]
  case X =>
    have h0 := LowerGateClass.evalL_X_ket (qs := qs) q (wr q 0 b)
    have h1 := LowerGateClass.evalL_X_ket (qs := qs) q (wr q 1 b)
    simp only [bit_wr_zero, bit_wr_one, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    rw [hadd, h0, h1, act_X]
    simp only [← wr_def, wr_wr_zero, wr_wr_one, ketComb]
    module
  case Z =>
    simp only [Letter.wPow, Letter.low, pow_zero, one_smul]
    have hm1 : ((-1 : ZOm)).toC = -1 := by rw [← ZOm.toC_one]; exact ZOm.toC_neg 1
    rw [hph (1 : ℚ) (-1) exp_one, Letter.mat, act_diag, hm1]
  case W =>
    simp only [Letter.wPow, Letter.low, pow_one]
    rw [LowerGateClass.evalL_id, act_W, ketComb, ketComb]
    module

/-- **The semantic bridge.** On a one-qubit superposition, the lowered word acts as its exact
matrix, up to the global phase `ω^{wCount w}` the machine's gate set cannot express. -/
theorem evalL_lowerWord_ketComb (q : ℕ) (w : Word) (b : qs.Basis) (α β : ℂ) :
    (omegaC ^ wCount w) • LowerGateClass.evalL (lowerWord q w) (ketComb q b α β)
      = ketComb q b (act (wordMat w) α β).1 (act (wordMat w) α β).2 := by
  induction w generalizing α β with
  | nil =>
    simp only [wCount, List.countP_nil, pow_zero, one_smul, lowerWord_nil, wordMat, act_id]
    rw [LowerGateClass.evalL_id]
  | cons x xs ih =>
    have hstep := evalL_letter_ketComb (qs := qs) q x b α β
    have hw : wCount (x :: xs) = wCount xs + x.wPow := by
      cases x <;> simp [wCount, List.countP_cons, Letter.isW, Letter.wPow]
    rw [hw, pow_add, lowerWord_cons, LowerGateClass.evalL_seq, ← smul_smul,
      ← LowerGateClass.evalL_smul, hstep, ih, wordMat, act_mul]

/-- **The semantic bridge on basis kets.** -/
theorem evalL_lowerWord_ket (q : ℕ) (w : Word) (b : qs.Basis) :
    (omegaC ^ wCount w) • LowerGateClass.evalL (lowerWord q w) (qs.ket b)
      = ketComb q b
          (act (wordMat w) (if RegEncoding.bit q b then 0 else 1)
            (if RegEncoding.bit q b then 1 else 0)).1
          (act (wordMat w) (if RegEncoding.bit q b then 0 else 1)
            (if RegEncoding.bit q b then 1 else 0)).2 := by
  rw [ket_eq_ketComb q b, evalL_lowerWord_ketComb]

end Bridge


/-! ## The approximation certificate

The synthesiser's certificate is an interval-arithmetic bound on the exact matrix (KLMPP,
arXiv:2203.10064 §3; Ross–Selinger, arXiv:1403.2975), computed outside Lean and entering here
as a named hypothesis about the EXACT entries of `wordMat w`. What is certified exactly, by
`decide` on the ring arithmetic, is the matrix itself (`wordMat w = M`); what is bounded is its
distance to the ideal rotation, and only up to a global phase `φ` (`|φ| = 1`): a Clifford+T word
realises `P(a) = diag(1, e^{iπa})` only up to a phase the gate set cannot express, and the
certifier's diamond distance is phase-invariant. -/

/-- The squared Frobenius distance of `φ · wordMat w` to `diag (1, e^{iπa})`. -/
noncomputable def frobSqErr (a : ℚ) (w : Word) (φ : ℂ) : ℝ :=
  ‖φ * (wordMat w).ea - 1‖ ^ 2 + ‖φ * (wordMat w).eb‖ ^ 2 + ‖φ * (wordMat w).ec‖ ^ 2
    + ‖φ * (wordMat w).ed - Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)‖ ^ 2

/-- **The certificate of one synthesised word**: there EXISTS a global phase `φ` (`|φ| = 1`) for
which the word's exact matrix is within `ε` of the ideal rotation `P(a) = diag(1, e^{iπa})` in
Frobenius norm (hence in operator norm). The phase is quantified existentially and is NOT
claimed to be a power of `ω`: for an angle that is not a multiple of `π/4` no Clifford+T word is
close to `P(a)` at a fixed phase, so a fixed-phase reading of this certificate is false. This is
measured data a certified synthesiser supplies per site; nothing in this file proves it for a
given word. -/
def CertifiedWord (a ε : ℚ) (w : Word) : Prop :=
  ∃ φ : ℂ, ‖φ‖ = 1 ∧ frobSqErr a w φ ≤ (ε : ℝ) ^ 2

/-! ## Operator-norm error up to a global phase

A global phase is unobservable: it cancels in every outcome probability. The predicate every
statement below uses is the channel layer's own `Tree.OpNormErrUpToPhase`
(`Lowering/Tree/ChannelPhase.lean`), with `Tree.errSound_of_opNorm_phase` giving the same
ledger item as the fixed-phase `errSound_of_opNorm`, and `Tree.OpNormErr.upToPhase` turning a
fixed-phase bound into an up-to-phase one. Nothing in this file restates it. -/

/-! ## Methods and roles -/

/-- The rotation-synthesis methods a site may use. `rossSelinger` and `direct` both lower to a
single word (`direct` is the panel's Ross–Selinger backend, arXiv:1403.2975); `fallback` is the
KLMPP measured form (arXiv:2203.10064 §3.3), one ancilla measured and a classically controlled
correction word; `mixed` is the KLMPP §3.5 mixture of words selected by one uniform integer. -/
inductive Method
  | direct | fallback | mixed | rossSelinger
  deriving DecidableEq, Repr, Inhabited

/-- Does the method lower to one Clifford+T word (no measurement, no mixture)? -/
def Method.isWordForm : Method → Bool
  | .direct | .rossSelinger => true
  | _ => false

/-- A method assignment: one method per role (`uniform m` is the constant assignment). -/
def RoleMethod (Role : Type) : Type := Role → Method

/-- The uniform assignment: one global method for every role. -/
def uniform {Role : Type} (m : Method) : RoleMethod Role := fun _ => m

theorem uniform_apply {Role : Type} (m : Method) (r : Role) : uniform m r = m := rfl

/-- A per-role assignment agrees with a uniform one exactly when it is constant. -/
theorem perRole_eq_uniform_iff {Role : Type} (f : RoleMethod Role) (m : Method) :
    f = uniform m ↔ ∀ r, f r = m :=
  ⟨fun h r => by rw [h]; rfl, fun h => funext h⟩

/-! ## The word contract: the construction a site really builds -/

/-- **The contract of one synthesised site, as the circuit it builds**: the den is the lowered
Clifford+T word, the peak is the library walk, there is no Toffoli, the charged T is the
environment's charge for the word's own quarter-turn rotations, and the ledger carries the one
item `ε` the certificate bounds. -/
def wordContract (E : CostEnv) (q : ℕ) (w : Word) (L : Finset ℕ) (ε : ℚ)
    (nm : String) : CoreContract where
  den := .unitary (lowerWord q w)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (lowerWord q w)) L'
  toffoli := 0
  rotations := rotationAngles (lowerWord q w)
  tExact := ((rotationAngles (lowerWord q w)).map E.tOfAngle).sum
  err := [⟨nm, ErrUnit.OperatorNorm, ε⟩]
  phaseExact := false

/-- **The validator obligation of a synthesised site.** -/
theorem honours_wordContract (E : CostEnv) (q : ℕ) (w : Word) (L : Finset ℕ) (ε : ℚ)
    (nm : String) (hq : q ∈ L)
    (hE : E.errSound [⟨nm, ErrUnit.OperatorNorm, ε⟩] (.unitary (lowerWord q w))) :
    Honours E (wordContract E q w L ε nm) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCount_lowerWord _ _ _).symm
      texact_eq := by
        show ((rotationAngles (lowerWord q w)).map E.tOfAngle).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ) + ((rotationAngles (lowerWord q w)).map E.tOfAngle).sum
        push_cast; ring
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := after_lowerWord q w L hq
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := wellFormed_lowerWord q w L hq

/-- The site's peak is its entry live set: a word allocates nothing. -/
theorem wordContract_peak (E : CostEnv) (q : ℕ) (w : Word) (L : Finset ℕ) (ε : ℚ) (nm : String)
    (hq : q ∈ L) : (wordContract E q w L ε nm).cost.peakQubits = L.card :=
  peakQubitsFor_lowerWord _ q w L hq

/-- A word's construction is exact in the sense the channel layer needs: every angle it
contains is a multiple of `1/4`. -/
theorem angles_quarter (q : ℕ) (w : Word) :
    ∀ a ∈ rotationAngles (lowerWord q w), ∃ j : ℤ, a = (j : ℚ) / 4 := by
  induction w with
  | nil => intro a ha; simp [rotationAngles] at ha
  | cons x xs ih =>
    intro a ha
    have ha' : a ∈ rotationAngles (x.low q) + rotationAngles (lowerWord q xs) := ha
    rcases Multiset.mem_add.mp ha' with h | h
    · cases x <;> simp [Letter.low, rotationAngles] at h <;> subst h
      · exact ⟨2, by norm_num⟩
      · exact ⟨-2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨4, by norm_num⟩
    · exact ih a h

/-- **The pricing convention of the exact word.** When the environment charges Clifford+T
rotations their own exact T cost (`1` for a `T` or `T†`, `0` for `S`, `S†`, `Z`), the charged T
of a word contract is exactly the word's T count. -/
structure CliffordTPricing (E : CostEnv) : Prop where
  t_quarter : E.tOfAngle (1/4) = 1
  t_half : E.tOfAngle (1/2) = 0
  t_one : E.tOfAngle 1 = 0

theorem wordContract_tExact_eq_tCount (E : CostEnv) (H : CliffordTPricing E) (q : ℕ) (w : Word)
    (L : Finset ℕ) (ε : ℚ) (nm : String) :
    (wordContract E q w L ε nm).tExact = (tCount w : ℚ) := by
  have hm : E.tOfAngle (-1/4 : ℚ) = 1 := by
    have h : (-1/4 : ℚ) = -(1/4 : ℚ) := by norm_num
    rw [h, E.tOfAngle_neg, H.t_quarter]
  have hm2 : E.tOfAngle (-1/2 : ℚ) = 0 := by
    have h : (-1/2 : ℚ) = -(1/2 : ℚ) := by norm_num
    rw [h, E.tOfAngle_neg, H.t_half]
  show ((rotationAngles (lowerWord q w)).map E.tOfAngle).sum = _
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hsplit : rotationAngles (lowerWord q (x :: xs))
        = rotationAngles (x.low q) + rotationAngles (lowerWord q xs) := rfl
    have ht : tCount (x :: xs) = tCount xs + (if x.isT = true then 1 else 0) := by
      cases x <;> simp [tCount, List.countP_cons, Letter.isT]
    rw [hsplit, Multiset.map_add, Multiset.sum_add, ih, ht]
    cases x
    case H => simp [Letter.low, rotationAngles, Letter.isT]
    case X => simp [Letter.low, rotationAngles, Letter.isT]
    case W => simp [Letter.low, rotationAngles, Letter.isT]
    case S =>
      rw [show rotationAngles (Letter.S.low q) = ({(1/2 : ℚ)} : Multiset ℚ) from rfl,
        Multiset.map_singleton, Multiset.sum_singleton, H.t_half]
      simp [Letter.isT]
    case Sdag =>
      rw [show rotationAngles (Letter.Sdag.low q) = ({(-1/2 : ℚ)} : Multiset ℚ) from rfl,
        Multiset.map_singleton, Multiset.sum_singleton, hm2]
      simp [Letter.isT]
    case Z =>
      rw [show rotationAngles (Letter.Z.low q) = ({(1 : ℚ)} : Multiset ℚ) from rfl,
        Multiset.map_singleton, Multiset.sum_singleton, H.t_one]
      simp [Letter.isT]
    case T =>
      rw [show rotationAngles (Letter.T.low q) = ({(1/4 : ℚ)} : Multiset ℚ) from rfl,
        Multiset.map_singleton, Multiset.sum_singleton, H.t_quarter]
      simp [Letter.isT]
      try push_cast
      try ring
    case Tdag =>
      rw [show rotationAngles (Letter.Tdag.low q) = ({(-1/4 : ℚ)} : Multiset ℚ) from rfl,
        Multiset.map_singleton, Multiset.sum_singleton, hm]
      simp [Letter.isT]
      try push_cast
      try ring

/-! ## The priced rotation contract (the sampled average) -/

/-- **The contract of a site as it is PRICED**: the den is the ideal rotation, and its charged
T is `E.tOfAngle a`, the sampled average of the pinned synthesis panel. The
construction above is what the site builds; this is what the board charges for it. -/
def rotationContract (E : CostEnv) (q : ℕ) (a : ℚ) (L : Finset ℕ) (ε : ℚ)
    (nm : String) : CoreContract where
  den := .unitary (LowGate.Phase q a)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (LowGate.Phase q a)) L'
  toffoli := 0
  rotations := {a}
  tExact := E.tOfAngle a
  err := [⟨nm, ErrUnit.OperatorNorm, ε⟩]
  phaseExact := false

theorem honours_rotationContract (E : CostEnv) (q : ℕ) (a : ℚ) (L : Finset ℕ) (ε : ℚ)
    (nm : String) (hq : q ∈ L)
    (hE : E.errSound [⟨nm, ErrUnit.OperatorNorm, ε⟩] (.unitary (LowGate.Phase q a))) :
    Honours E (rotationContract E q a L ε nm) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := by
        show (0 : ℕ) = toffoliCount E.negation (.unitary (LowGate.Phase q a))
        rfl
      texact_eq := by
        show E.tOfAngle a = E.tOfToffoli * ((0 : ℕ) : ℚ)
          + ((rotationAnglesM (.unitary (LowGate.Phase q a))).map E.tOfAngle).sum
        show E.tOfAngle a = E.tOfToffoli * ((0 : ℕ) : ℚ)
          + (({a} : Multiset ℚ).map E.tOfAngle).sum
        push_cast; simp
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := by
    show QubitCount.after (LowGate.Phase q a) true L = L
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
      Finset.singleton_subset_iff, hq]
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := by
    show LowGate.usedQubits (LowGate.Phase q a) ⊆ L
    simp [LowGate.usedQubits, Finset.singleton_subset_iff, hq]

/-- **Construction and price agree on qubits and Toffolis.** The word a site builds and the
rotation it is priced as have the same peak (both allocate nothing) and the same Toffoli count
(zero), so the sampled-average price changes only the T column. -/
theorem rotation_word_same_peak (E : CostEnv) (q : ℕ) (a : ℚ) (w : Word) (L : Finset ℕ)
    (ε : ℚ) (nm : String) (hq : q ∈ L) :
    (rotationContract E q a L ε nm).cost.peakQubits
      = (wordContract E q w L ε nm).cost.peakQubits := by
  rw [wordContract_peak E q w L ε nm hq]
  show LowGate.peakQubitsFor E.negation (LowGate.Phase q a) L = L.card
  simp [LowGate.peakQubitsFor, QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor,
    LowGate.resources, Finset.union_eq_left, Finset.singleton_subset_iff, hq]

/-- **The pricing gap, stated.** The priced T of a site equals the exact T of the word it
builds exactly when the environment charges that angle the word's own T count. Under
sampled-average pricing the left side is the table mean, so the two agree only on average, never
per angle; per-angle certified pricing is the open task. -/
theorem priced_eq_exact_iff (E : CostEnv) (H : CliffordTPricing E) (q : ℕ) (a : ℚ) (w : Word)
    (L : Finset ℕ) (ε : ℚ) (nm : String) :
    (rotationContract E q a L ε nm).tExact = (wordContract E q w L ε nm).tExact
      ↔ E.tOfAngle a = (tCount w : ℚ) := by
  rw [wordContract_tExact_eq_tCount E H q w L ε nm]
  exact Iff.rfl

/-! ## The sampled-mean table (a data hypothesis) -/

/-- **The sampled panel as a data hypothesis** (the pinned sampled-mean panel,
sha-pinned; rotations are charged the panel's sampled mean). `grid k` is the panel's grid
epsilon `10^{-k}`; `meanT m k` is the measured mean expected T of method `m` at that row.
Nothing in this file proves any value: the table is measured data and is never promoted to a
theorem.

`inPanel ε` is the flag the cost layer calls `in_panel`: it holds exactly when the grid rule
finds a row of the table at or finer than the site epsilon. `in_panel`'s defining property is
`row_in_panel`: a priced site's row lies inside `[kLo, kHi]`, pinned here at the panel's own
range `4 … 15`. A site finer than every row is NOT in the panel; it has no measured mean and is
priced by the caller at the constructive upper estimate instead, which this structure does not
model. Extending the panel moves `kHi`; no statement below reads the numeral. -/
structure SampledMeanTable where
  meanT : Method → ℕ → ℚ
  kLo : ℕ := 4
  kHi : ℕ := 15
  /-- The row a site at epsilon `ε` is priced at: the largest grid epsilon `≤ ε`. -/
  row : ℚ → ℕ
  inPanel : ℚ → Prop
  /-- **The panel bound**: a priced site's row is one of the table's own rows. -/
  row_in_panel : ∀ ε, inPanel ε → kLo ≤ row ε ∧ row ε ≤ kHi
  /-- Rounding rule: the chosen row's grid epsilon does not exceed the site epsilon. -/
  row_le : ∀ ε, inPanel ε → (1 : ℚ) / 10 ^ (row ε) ≤ ε
  /-- and it is the largest such grid epsilon in the panel. -/
  row_max : ∀ ε k, inPanel ε → kLo ≤ k → k ≤ kHi → (1 : ℚ) / 10 ^ k ≤ ε → row ε ≤ k

/-- A cost environment prices the site `(a, ε)` of method `m` at the table row. -/
def PricesAtRow (E : CostEnv) (T : SampledMeanTable) (m : Method) (a ε : ℚ) : Prop :=
  T.inPanel ε ∧ E.tOfAngle a = T.meanT m (T.row ε)

/-- **The charged T of `n` sites at one row is `n × mean_T(row)`**, exactly, as an exact
rational (the `t_exact` sum is rounded up once at the root, never per node). -/
theorem charged_sites (E : CostEnv) (T : SampledMeanTable) (m : Method) (a ε : ℚ)
    (h : PricesAtRow E T m a ε) (n : ℕ) (q : ℕ) (L : Finset ℕ) (nm : String) :
    (n : ℚ) * (rotationContract E q a L ε nm).tExact = (n : ℚ) * T.meanT m (T.row ε) := by
  rw [show (rotationContract E q a L ε nm).tExact = E.tOfAngle a from rfl, h.2]

/-- **A priced site is priced at a row of the table**: its row lies inside the panel's own
range. This is the content of the cost layer's `in_panel` flag. -/
theorem row_bounds (T : SampledMeanTable) {ε : ℚ} (h : T.inPanel ε) :
    T.kLo ≤ T.row ε ∧ T.row ε ≤ T.kHi :=
  T.row_in_panel ε h

/-! ## `phaseExact` is declared false

`CoreContract.phaseExact` is the interface field a caller reads when the phase it applies must
be exact. A synthesised rotation applies the ideal phase only to within the site's `ε`, so both
contracts of this file declare `phaseExact := false`; the two theorems below record that a
hypothesis of the form `PhaseExactSite c` does not hold for them. No connector reads the field
yet, so this is a declaration, not a semantic guarantee. -/

/-- The hypothesis a caller must state when the construction's phase must be exact. -/
def PhaseExactSite (c : CoreContract) : Prop := c.phaseExact = true

/-- **A synthesised word is not an exact-phase site.** -/
theorem not_phaseExactSite_wordContract (E : CostEnv) (q : ℕ) (w : Word) (L : Finset ℕ) (ε : ℚ)
    (nm : String) : ¬ PhaseExactSite (wordContract E q w L ε nm) := by
  simp [PhaseExactSite, wordContract]

/-- **A priced rotation is not an exact-phase site**, whatever the angle: the price is the
panel's sampled mean of a synthesis that is exact only to the site's `ε`. -/
theorem not_phaseExactSite_rotationContract (E : CostEnv) (q : ℕ) (a : ℚ) (L : Finset ℕ)
    (ε : ℚ) (nm : String) : ¬ PhaseExactSite (rotationContract E q a L ε nm) := by
  simp [PhaseExactSite, rotationContract]

/-- **Consequence**: a caller that requires every part of a composite to apply an exact phase
cannot admit a synthesised rotation among them. -/
theorem no_exact_phase_block (E : CostEnv) (q : ℕ) (a : ℚ) (L : Finset ℕ) (ε : ℚ) (nm : String)
    (cs : List CoreContract) (hmem : rotationContract E q a L ε nm ∈ cs) :
    ¬ (∀ c ∈ cs, PhaseExactSite c) := fun h =>
  not_phaseExactSite_rotationContract E q a L ε nm (h _ hmem)

/-! ## A concrete table and the coarse-row negative control -/

/-- A one-row table: the `k = 12` direct row of the sampled panel, with the panel flag true
only at that row's own epsilon. Enough to state the negative control; it is not the panel. -/
def oneRowTable : SampledMeanTable where
  meanT := fun m k => if m = Method.direct then (if k = 12 then 250685/2048 else 0) else 0
  row := fun _ => 12
  inPanel := fun ε => ε = 1 / 10 ^ 12
  row_in_panel := fun _ _ => by constructor <;> norm_num
  row_le := fun ε h => by
    have h' : ε = 1 / 10 ^ 12 := h
    subst h'
    norm_num
  row_max := fun ε k h hlo hhi hle => by
    have h' : ε = 1 / 10 ^ 12 := h
    subst h'
    show 12 ≤ k
    by_contra hlt
    push_neg at hlt
    interval_cases k <;> norm_num at hle

/-- A cost environment that charges every rotation the `k = 11` direct row's mean — the row one
step COARSER than a site at `ε = 10^{-12}`. -/
def coarseEnv : CostEnv where
  negation := .oneQubit
  tOfAngle := fun _ => 57509/512
  tOfToffoli := 4
  tOfAngle_neg := fun _ => rfl
  errSound := fun _ _ => True
  errSound_id := trivial
  errSound_exact := fun _ => trivial
  errSound_seq := fun _ _ => trivial
  errSound_adj := fun _ _ => trivial

/-- **The negative control, as a theorem.** A site at `ε = 10^{-12}` priced at the coarser
`k = 11` row is NOT priced at its row: `PricesAtRow` forces the `k = 12` mean, and the two
means differ. Nothing in this file lets a coarser row stand in for the site's own. -/
theorem not_pricesAtRow_coarse (a : ℚ) :
    ¬ PricesAtRow coarseEnv oneRowTable Method.direct a (1 / 10 ^ 12) := by
  rintro ⟨-, h⟩
  rw [show coarseEnv.tOfAngle a = (57509/512 : ℚ) from rfl,
    show oneRowTable.meanT Method.direct (oneRowTable.row (1 / 10 ^ 12)) = (250685/2048 : ℚ)
      from rfl] at h
  norm_num at h

/-- …and the row the site IS priced at is the `k = 12` one. -/
theorem oneRowTable_row_twelve : oneRowTable.row (1 / 10 ^ 12) = 12 := rfl

/-! ## Mixed: an exact-dyadic mixture of words -/

/-- **A mixed-fallback site**: `n` candidate words with integer counts summing to `2^B`,
selected by one uniform `B`-bit integer, approximating the rotation `P(a)` on qubit `q`
(KLMPP arXiv:2203.10064 §3.5). The weights are exact dyadic rationals `cnt j / 2^B`: there is
no sampling-rounding term. -/
def mixedSite (q : ℕ) (a : ℚ) (n : ℕ) (hn : 0 < n) (B : ℕ) (hB : B ≤ 168)
    (cnt : Fin n → ℕ) (hsum : ∑ j, cnt j = 2 ^ B) (words : Fin n → Word) : SamplingSite where
  n := n
  hn := hn
  B := B
  hB := hB
  cnt := cnt
  hsum := hsum
  circ := fun j => .unitary (lowerWord q (words j))
  ideal := .unitary (LowGate.Phase q a)

@[simp] theorem mixedSite_weight (q : ℕ) (a : ℚ) (n : ℕ) (hn : 0 < n) (B : ℕ) (hB : B ≤ 168)
    (cnt : Fin n → ℕ) (hsum : ∑ j, cnt j = 2 ^ B) (words : Fin n → Word) (j : Fin n) :
    (mixedSite q a n hn B hB cnt hsum words).weight j = (cnt j : ℚ) / 2 ^ B := rfl

/-- **Every outcome of a mixed site is a Clifford+T word**, and its Toffoli count is zero. -/
theorem mixedSite_circ_toffoli (q : ℕ) (a : ℚ) (n : ℕ) (hn : 0 < n) (B : ℕ) (hB : B ≤ 168)
    (cnt : Fin n → ℕ) (hsum : ∑ j, cnt j = 2 ^ B) (words : Fin n → Word) (m : NegationMethod)
    (j : Fin n) :
    toffoliCount m ((mixedSite q a n hn B hB cnt hsum words).circ j) = 0 :=
  toffoliCount_lowerWord m q (words j)

/-- **The certified mixture bound.** If every candidate word is `ε j`-close to the ideal
rotation in operator norm **at a fixed phase** (`OpNormErr`, the hypothesis the library's
`mixClose_of_opNorm` takes), the mixture is half-diamond close to it with the exact-dyadic
weighted bound `2 Σ_j (cnt j / 2^B) ε j` — no sampling-rounding term. Draws must be fresh per
site (`IndepPerSite`); the whole-run bound is `Tree.channel_mixture_fresh`.

The fixed-phase hypothesis is the restrictive part, and this theorem does not claim it holds
for synthesised words: a Clifford+T word meets the certifier's bound only up to a global phase
(`Tree.OpNormErrUpToPhase`). The phase-invariant mixture bound needs the up-to-phase
mixture lemma of the channel layer and is not proved here. -/
theorem mixedSite_mixClose {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (U : LowUnitary qs) (q : ℕ) (a : ℚ) (n : ℕ) (hn : 0 < n) (B : ℕ)
    (hB : B ≤ 168) (cnt : Fin n → ℕ) (hsum : ∑ j, cnt j = 2 ^ B) (words : Fin n → Word)
    (ε : Fin n → ℚ) (hε0 : ∀ j, 0 ≤ ε j)
    (hε : ∀ j, OpNormErr qs (ε j) (lowerWord q (words j)) (LowGate.Phase q a)) :
    MixClose qs (2 * ∑ j, ((cnt j : ℚ) / 2 ^ B) * ε j)
      (mixedSite q a n hn B hB cnt hsum words) := by
  have h := mixClose_of_opNorm (qs := qs) U (mixedSite q a n hn B hB cnt hsum words)
    (LowGate.Phase q a) (fun j => lowerWord q (words j)) rfl (fun _ => rfl) ε hε hε0
  exact h

/-! ## Fallback: the measured form -/

/-- **The KLMPP fallback form** (arXiv:2203.10064 §3.3, Fig. 1): the projective word `v` on the
target between two CNOTs to one ancilla, the ancilla measured and reset, and the fallback word
`fb` applied exactly when the outcome is `1`. The correction is `condOnLast`, the only
feed-forward shape `Construct/MeasuredX.lean` admits. -/
def fallbackDen (q anc : ℕ) (v fb : Word) : Shor.VE2.MLowGateX :=
  Shor.VE2.MLowGateX.seq (Shor.VE2.MLowGateX.unitary (LowGate.CNOT q anc))
    (Shor.VE2.MLowGateX.seq (Shor.VE2.MLowGateX.unitary (lowerWord q v))
      (Shor.VE2.MLowGateX.seq (Shor.VE2.MLowGateX.unitary (LowGate.CNOT q anc))
        (Shor.VE2.MLowGateX.seq (Shor.VE2.MLowGateX.measureReset anc)
          (X.condOnLast (lowerWord q fb)))))

theorem fallbackDen_shaped (q anc : ℕ) (v fb : Word) : X.ShapedX (fallbackDen q anc v fb) :=
  ⟨trivial, trivial, trivial, trivial, X.shapedX_condOnLast _⟩

/-- The fallback (and so the mixed-fallback) form is not coherent: its den contains a
measurement, so `conn_ctrl` and `conn_adj` refuse it (`Tree.measured_not_coherent`). -/
theorem fallbackDen_not_coherent (q anc : ℕ) (v fb : Word) :
    X.coherentX (fallbackDen q anc v fb) = false := rfl

/-- **Exact cost of the fallback form**: no Toffoli. -/
theorem fallbackDen_toffoli (m : NegationMethod) (q anc : ℕ) (v fb : Word) :
    X.toffoliCountX m (fallbackDen q anc v fb) = 0 := by
  simp [fallbackDen, X.toffoliCountX, X.resourcesX, X.condOnLast, GateResources.seq,
    LowGate.resources, resources_lowerWord]

/-- **Exact cost of the fallback form**: one measurement. -/
theorem fallbackDen_measCount (q anc : ℕ) (v fb : Word) :
    X.measCount (fallbackDen q anc v fb) = 1 := rfl

/-- **Exact cost of the fallback form**: the rotation multiset is the projective word's angles
plus the fallback word's, the fallback being charged at its firing branch (an upper bound on
the expected T, exact on the branch that fires). -/
theorem fallbackDen_rotationAngles (q anc : ℕ) (v fb : Word) :
    X.rotationAnglesX (fallbackDen q anc v fb)
      = rotationAngles (lowerWord q v) + rotationAngles (lowerWord q fb) := by
  show 0 + (rotationAngles (lowerWord q v) + (0 + (0 + rotationAngles (lowerWord q fb)))) = _
  simp [add_assoc]

/-! ## Witnesses (checked by `decide`) -/

/-- `T` itself is the one-letter word for `θ = π/4`, lowered to one `Phase` gate. -/
example (q : ℕ) : lowerWord q [Letter.T] = LowGate.seq (LowGate.Phase q (1/4)) LowGate.id := rfl

example : tCount [Letter.T] = 1 := by decide

/-- The exact matrix of `T` is `diag(1, ω)`. -/
example : wordMat [Letter.T] = ⟨{ a := 1, d := ZOm.om }, 0⟩ := by decide

/-- A nontrivial Ross–Selinger word (arXiv:1403.2975), produced by a certified
synthesiser for the turn `1/16` (`LowGate.Phase` angle `1/8` in units of `π`) at
`ε = 10^{-4}`: 112 letters, 43 `T`s. Its full exact matrix is a large kernel computation, so
only its T count is checked here; the sixteen-letter prefix below exercises the ring
arithmetic end to end. -/
def rsWitness : Word :=
[
  .S, .S, .X, .H, .S, .T, .H, .S, .T, .H, .S, .T,
  .H, .T, .H, .S, .T, .H, .T, .H, .S, .T, .H, .S,
  .T, .H, .S, .T, .H, .T, .H, .S, .T, .H, .T, .H,
  .S, .T, .H, .S, .T, .H, .S, .T, .H, .S, .T, .H,
  .S, .T, .H, .T, .H, .T, .H, .T, .H, .T, .H, .S,
  .T, .H, .T, .H, .T, .H, .T, .H, .T, .H, .S, .T,
  .H, .T, .H, .S, .T, .H, .T, .H, .T, .H, .S, .T,
  .H, .S, .T, .H, .T, .H, .T, .H, .S, .T, .H, .S,
  .T, .H, .S, .T, .H, .T, .H, .T, .H, .T, .H, .T,
  .H, .T, .H, .S]


set_option maxRecDepth 4000 in
example : tCount rsWitness = 43 := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The exact matrix over `ℤ[1/√2, i]` of the word's sixteen-letter prefix, checked by
`decide`: `(2 + 2ω² − 2ω³, −2ω − 4ω³; −4ω − 2ω³, 2 + 2ω − 2ω²) / √2⁵`. -/
example : wordMat (rsWitness.take 16) =
    ⟨{ a := ⟨2, 0, 2, -2⟩, b := ⟨0, -2, 0, -4⟩,
       c := ⟨0, -4, 0, -2⟩, d := ⟨2, 2, -2, 0⟩ }, 5⟩ := by decide

example : tCount (rsWitness.take 16) = 4 := by decide

/-- The `k = 12` direct row of the pinned sampled-mean panel (`ε = 10^{-12}`,
mean `T = 250685/2048`): a hundred direct sites at that row are charged `25068500/2048` T
exactly, as an exact rational. -/
example : (100 : ℚ) * (250685/2048) = 25068500/2048 := by norm_num

end ForShor.Lowering.Construct.Synthesis
