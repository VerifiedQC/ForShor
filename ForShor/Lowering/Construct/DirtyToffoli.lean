import ForShor.Lowering.Construct.MeasuredX
import ForShor.ShorVerification.Implementation.Readout.LocalitySpectator

/-!
# Constructions: the two dirty-target Toffoli variants

`Shor.LowGate.Toffoli` is a primitive of the library's target language: its cost is whatever the
resource model charges one `Toffoli`. A submission that prices a Toffoli by a *T* count must
instead exhibit the Clifford+T circuit it means, and prove that circuit is a Toffoli. This file
builds the two dirty-target forms over `H`, `CNOT` and `LowGate.Phase q a` (`a : ℚ` in units of
`π`, so `T = 1/4`, `T† = -(1/4)`, `S = diag(1, i) = 1/2`), and proves, for each, its exact gate
list, its exact rotation multiset, its exact Toffoli count (zero), its wires, its peak, its
well-formed walk, and its exact action at every `LowerGateClass`.

* **`ancillaFree`** — the seven-T Clifford+T Toffoli of Nielsen and Chuang, Fig. 4.9 (see also
  Amy, Maslov, Mosca and Roetteler, arXiv:1206.0758, Fig. 1): seven odd-quarter rotations, two
  `H`, six `CNOT`, no helper qubit, and the target may be in any (dirty) state. This is the
  rankable `ancilla_free_7t` form.
* **`andCompute`** — the four-T logical-AND computation of Gidney, arXiv:1709.06648, Fig. 2:
  four odd-quarter rotations and one `S` (Clifford), two `H`, six `CNOT`, writing `c₁ ∧ c₂` onto
  a helper qubit known to be `|0⟩` (allocated by `LowGate.zeroExtend r 1`).
* **`measured`** — the rankable `clean_helper_4t` dirty-target Toffoli: `andCompute`, a `CNOT`
  from the helper onto the target, and the measurement-based uncompute of the AND (`H`, measure
  and reset, and `CZ` on the two controls iff the outcome is `1`; Gidney, arXiv:1709.06648,
  Fig. 3, after Jones, arXiv:1212.5069). Four odd-quarter rotations, one measurement, one clean
  helper live during the gate. It is a measured construction, so it lives in the library's
  existing extended language `Shor.VE2.MLowGateX` through `Construct/MeasuredX.lean`.
* **`coherent8T`** — `andCompute ; CNOT helper → t ; andCompute†`, the measurement-free
  realisation with one clean helper and eight odd-quarter rotations. **This is the fallback
  form, not the rankable four-T one**; it is what a caller must use where coherent control or an
  adjoint is required.
-/

namespace ForShor.Lowering.Construct.DirtyToffoli

open Shor ForShor.Lowering.Tree

/-! ## Lists of one- and two-qubit primitives

A Clifford+T construction is a list of primitives (`H`, `X`, `Phase`, `CNOT`, `Toffoli`), run
first gate first. None of them allocates, so the walks of the contract layer collapse: the live
set never changes and the peak is its size. This is the Clifford+T analogue of
`Construct/Basic.lean`'s classical layer, which covers `X`, `CNOT` and `Toffoli` only. -/

/-- The primitives: the gates that act on named qubits and allocate nothing. -/
def isPrim : LowGate → Bool
  | .H _ => true
  | .X _ => true
  | .Phase _ _ => true
  | .CNOT _ _ => true
  | .Toffoli _ _ _ => true
  | _ => false

/-- A gate list, first gate first. -/
def gseq : List LowGate → LowGate
  | [] => .id
  | g :: gs => .seq g (gseq gs)

/-- The qubits a gate list acts on. -/
def usedL : List LowGate → Finset ℕ
  | [] => ∅
  | g :: gs => g.usedQubits ∪ usedL gs

/-- Every gate of the list is a primitive. -/
def AllPrim (gs : List LowGate) : Prop := ∀ g ∈ gs, isPrim g = true

theorem usedL_append (l₁ l₂ : List LowGate) : usedL (l₁ ++ l₂) = usedL l₁ ∪ usedL l₂ := by
  induction l₁ with
  | nil => simp [usedL]
  | cons g gs ih => simp [usedL, ih, Finset.union_assoc]

theorem allPrim_append {l₁ l₂ : List LowGate} (h₁ : AllPrim l₁) (h₂ : AllPrim l₂) :
    AllPrim (l₁ ++ l₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem after_prim {g : LowGate} (h : isPrim g = true) (d : Bool) (L : Finset ℕ) :
    QubitCount.after g d L = L ∪ g.usedQubits := by
  cases g <;> first | rfl | exact absurd h (by simp [isPrim])

theorem peak_prim {g : LowGate} (h : isPrim g = true) (m : NegationMethod) (d : Bool)
    (L : Finset ℕ) :
    QubitCount.peak (QubitCount.scratchFor m) g d L = (L ∪ g.usedQubits).card := by
  cases g <;> first | rfl | exact absurd h (by simp [isPrim])

theorem wf_prim {g : LowGate} (h : isPrim g = true) (d : Bool) (L : Finset ℕ) :
    QubitCount.WellFormed g d L ↔ g.usedQubits ⊆ L := by
  cases g <;> first | exact Iff.rfl | exact absurd h (by simp [isPrim])

@[simp] theorem usedQubits_gseq (gs : List LowGate) : (gseq gs).usedQubits = usedL gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    show g.usedQubits ∪ (gseq gs).usedQubits = _
    rw [ih]
    rfl

/-- A primitive list whose qubits are live leaves the live set alone, in either direction. -/
theorem after_gseq {gs : List LowGate} (hp : AllPrim gs) (d : Bool) {L : Finset ℕ}
    (hsub : usedL gs ⊆ L) : QubitCount.after (gseq gs) d L = L := by
  induction gs generalizing L with
  | nil => cases d <;> rfl
  | cons g gs ih =>
    have hg : isPrim g = true := hp g (List.mem_cons_self)
    have hps : AllPrim gs := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [usedL, Finset.union_subset_iff] at hsub
    cases d with
    | true =>
      show QubitCount.after (gseq gs) true (QubitCount.after g true L) = L
      rw [after_prim hg, Finset.union_eq_left.mpr hsub.1, ih hps hsub.2]
    | false =>
      show QubitCount.after g false (QubitCount.after (gseq gs) false L) = L
      rw [ih hps hsub.2, after_prim hg, Finset.union_eq_left.mpr hsub.1]

/-- The peak of a primitive list whose qubits are live is the size of the live set. -/
theorem peak_gseq {gs : List LowGate} (hp : AllPrim gs) (m : NegationMethod) (d : Bool)
    {L : Finset ℕ} (hsub : usedL gs ⊆ L) :
    QubitCount.peak (QubitCount.scratchFor m) (gseq gs) d L = L.card := by
  induction gs generalizing L with
  | nil => cases d <;> rfl
  | cons g gs ih =>
    have hg : isPrim g = true := hp g (List.mem_cons_self)
    have hps : AllPrim gs := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [usedL, Finset.union_subset_iff] at hsub
    cases d with
    | true =>
      show max (QubitCount.peak (QubitCount.scratchFor m) g true L)
          (QubitCount.peak (QubitCount.scratchFor m) (gseq gs) true
            (QubitCount.after g true L)) = L.card
      rw [peak_prim hg, after_prim hg, Finset.union_eq_left.mpr hsub.1, ih hps hsub.2, max_self]
    | false =>
      show max (QubitCount.peak (QubitCount.scratchFor m) (gseq gs) false L)
          (QubitCount.peak (QubitCount.scratchFor m) g false
            (QubitCount.after (gseq gs) false L)) = L.card
      rw [ih hps hsub.2, after_gseq hps false hsub.2, peak_prim hg,
        Finset.union_eq_left.mpr hsub.1, max_self]

/-- A primitive list whose qubits are live is well formed, in either direction. -/
theorem wf_gseq {gs : List LowGate} (hp : AllPrim gs) (d : Bool) {L : Finset ℕ}
    (hsub : usedL gs ⊆ L) : QubitCount.WellFormed (gseq gs) d L := by
  induction gs generalizing L with
  | nil => cases d <;> trivial
  | cons g gs ih =>
    have hg : isPrim g = true := hp g (List.mem_cons_self)
    have hps : AllPrim gs := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [usedL, Finset.union_subset_iff] at hsub
    cases d with
    | true =>
      refine ⟨(wf_prim hg true L).mpr hsub.1, ?_⟩
      rw [after_prim hg, Finset.union_eq_left.mpr hsub.1]
      exact ih hps hsub.2
    | false =>
      refine ⟨ih hps hsub.2, ?_⟩
      rw [after_gseq hps false hsub.2]
      exact (wf_prim hg false L).mpr hsub.1

/-! ## Semantics of a gate list -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

@[simp] theorem evalL_gseq_nil (ψ : qs.State) :
    LowerGateClass.evalL (gseq []) ψ = ψ := LowerGateClass.evalL_id ψ

@[simp] theorem evalL_gseq_cons (g : LowGate) (gs : List LowGate) (ψ : qs.State) :
    LowerGateClass.evalL (gseq (g :: gs)) ψ
      = LowerGateClass.evalL (gseq gs) (LowerGateClass.evalL g ψ) :=
  LowerGateClass.evalL_seq _ _ _

theorem evalL_gseq_append (l₁ l₂ : List LowGate) (ψ : qs.State) :
    LowerGateClass.evalL (gseq (l₁ ++ l₂)) ψ
      = LowerGateClass.evalL (gseq l₂) (LowerGateClass.evalL (gseq l₁) ψ) := by
  induction l₁ generalizing ψ with
  | nil => simp
  | cons g gs ih => simp [ih]

/-- Write one qubit of a basis state. -/
def wset (q : ℕ) (v : Bool) (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat (qubitReg q) (if v then 1 else 0) b

@[simp] theorem bit_wset_self (q : ℕ) (v : Bool) (b : qs.Basis) :
    RegEncoding.bit q (wset q v b) = v := by
  cases v <;> simp [wset]

theorem bit_wset_ne {p q : ℕ} (h : p ≠ q) (v : Bool) (b : qs.Basis) :
    RegEncoding.bit p (wset q v b) = RegEncoding.bit p b := by
  apply RegEncoding.bit_writeNat_out
  simpa [qubitReg, Reg.singleton] using h

@[simp] theorem wset_wset (q : ℕ) (v u : Bool) (b : qs.Basis) :
    wset q v (wset q u b) = wset q v b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases h : p = q
  · subst h; simp
  · simp [bit_wset_ne h]

theorem wset_self (q : ℕ) (b : qs.Basis) : wset q (RegEncoding.bit q b) b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases h : p = q
  · subst h; simp
  · simp [bit_wset_ne h]

theorem wset_eq_self {q : ℕ} {v : Bool} {b : qs.Basis} (h : RegEncoding.bit q b = v) :
    wset q v b = b := h ▸ wset_self q b

theorem cnotBasis_eq_wset {c t : ℕ} (h : c ≠ t) (b : qs.Basis) :
    cnotBasis c t b = wset t (xor (RegEncoding.bit c b) (RegEncoding.bit t b)) b := by
  by_cases hc : RegEncoding.bit c b = true
  · cases ht : RegEncoding.bit t b <;> simp [cnotBasis, h, hc, ht, wset]
  · simp only [Bool.not_eq_true] at hc
    cases ht : RegEncoding.bit t b <;>
      simp [cnotBasis, h, hc, ht, wset_eq_self ht]

theorem toffoliBasis_eq_wset {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (b : qs.Basis) :
    toffoliBasis c₁ c₂ t b
      = wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) (RegEncoding.bit t b)) b := by
  have hbad : ¬ (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) := by
    rintro (h | h | h)
    exacts [h12 h, h1t h, h2t h]
  by_cases hc : RegEncoding.bit c₁ b ∧ RegEncoding.bit c₂ b
  · cases ht : RegEncoding.bit t b <;>
      simp [toffoliBasis, hbad, hc, ht, wset, hc.1, hc.2]
  · have hf : (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) = false := by
      by_cases h1 : RegEncoding.bit c₁ b = true <;> by_cases h2 : RegEncoding.bit c₂ b = true <;>
        simp_all
    cases ht : RegEncoding.bit t b <;>
      simp [toffoliBasis, hbad, hc, ht, hf, wset_eq_self ht]

/-! ### Phases -/

/-- The scalar `e^{iπa}` one `LowGate.Phase _ a` applies. -/
noncomputable def om (a : ℚ) : ℂ := Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)

@[simp] theorem om_zero : om 0 = 1 := by simp [om]

theorem om_add (a c : ℚ) : om a * om c = om (a + c) := by
  rw [om, om, om, ← Complex.exp_add, Angle.toReal_add]
  push_cast
  ring_nf

@[simp] theorem om_mul_om (z : ℂ) (a c : ℚ) : z * om a * om c = z * om (a + c) := by
  rw [mul_assoc, om_add]

@[simp] theorem om_one : om 1 = -1 := by
  have h : ((Angle.toReal (1 : ℚ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    simp [Angle.toReal]
  rw [om, h]
  exact Complex.exp_pi_mul_I

theorem om_half : om (1/2) = Complex.I := by
  have h : ((Angle.toReal (1/2 : ℚ) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
    simp [Angle.toReal]
    push_cast
    ring
  rw [om, h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem om_neg_half : om (-(1/2)) = -Complex.I := by
  have h : ((Angle.toReal (-(1/2) : ℚ) : ℝ) : ℂ) = -((Real.pi : ℂ) / 2) := by
    simp [Angle.toReal]
    push_cast
    ring
  rw [om, h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- The coefficient the measured branch of the AND leaves behind: `S` cancels the `-i`. -/
theorem half_two_I : (1 / 2 : ℂ) * (-Complex.I - Complex.I) * Complex.I = 1 := by
  rw [show (1 / 2 : ℂ) * (-Complex.I - Complex.I) * Complex.I
      = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
  norm_num

theorem evalL_Phase_smul (q : ℕ) (a : ℚ) (z : ℂ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.Phase q a) (z • qs.ket b)
      = (if RegEncoding.bit q b then z * om a else z) • qs.ket b := by
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_Phase_ket]
  by_cases h : RegEncoding.bit q b = true <;> simp [h, om, smul_smul, mul_comm]

theorem evalL_CNOT_smul (c t : ℕ) (z : ℂ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.CNOT c t) (z • qs.ket b)
      = z • qs.ket (cnotBasis c t b) := by
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_CNOT_ket]

theorem evalL_H_wset (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.H q) (qs.ket b)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b)
            + (if RegEncoding.bit q b then (-1 : ℂ) else 1) • qs.ket (wset q true b)) :=
  LowerGateClass.evalL_H_ket q b

theorem invSqrt2_sq : ((1 / Real.sqrt (2 : ℝ) : ℂ)) * ((1 / Real.sqrt (2 : ℝ) : ℂ)) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The Hadamard on a two-ket superposition of the qubit it acts on.** -/
theorem evalL_H_two (q : ℕ) (b : qs.Basis) (z₀ z₁ : ℂ) :
    LowerGateClass.evalL (LowGate.H q)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) • (z₀ • qs.ket (wset q false b)
          + z₁ • qs.ket (wset q true b)))
      = ((1 / 2 : ℂ) * (z₀ + z₁)) • qs.ket (wset q false b)
        + ((1 / 2 : ℂ) * (z₀ - z₁)) • qs.ket (wset q true b) := by
  have e0 : LowerGateClass.evalL (LowGate.H q) (qs.ket (wset q false b))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b) + (1 : ℂ) • qs.ket (wset q true b)) := by
    rw [evalL_H_wset, bit_wset_self]
    simp
  have e1 : LowerGateClass.evalL (LowGate.H q) (qs.ket (wset q true b))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b) + (-1 : ℂ) • qs.ket (wset q true b)) := by
    rw [evalL_H_wset, bit_wset_self]
    simp
  have hc := invSqrt2_sq
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add, LowerGateClass.evalL_smul,
    LowerGateClass.evalL_smul, e0, e1]
  match_scalars
  · linear_combination (z₀ + z₁) * hc
  · linear_combination (z₀ - z₁) * hc

end Semantics

/-! ## The Clifford+T gates in the library's angle convention

An angle is a multiple of `π`, so `T = Phase q (1/4)` is `diag(1, e^{iπ/4})`,
`T† = Phase q (-(1/4))` and `S = Phase q (1/2) = diag(1, i)`. -/

/-- `T` on `q`. -/
def tG (q : ℕ) : LowGate := .Phase q (1/4)

/-- `T†` on `q`. -/
def tAdjG (q : ℕ) : LowGate := .Phase q (-(1/4))

/-- `S = diag(1, i)` on `q`. -/
def sG (q : ℕ) : LowGate := .Phase q (1/2)

/-- The doubly-controlled phase the two constructions share: `-π/2` or `π/2` on the branch where
both controls are set, nothing elsewhere. -/
def ccPhase (A B v : Bool) : ℚ := if A && B then (if v then 1/2 else -(1/2)) else 0

/-- The phase a controlled `S` applies. -/
def ctrlPhase (A B : Bool) : ℚ := if A && B then 1/2 else 0

/-! ## A. The ancilla-free seven-T Toffoli (Nielsen–Chuang, Fig. 4.9)

The target may be in any state — it is never assumed `|0⟩` — and no helper qubit is used, so
this is the `ancilla_free_7t` dirty-target variant. The control block is written after the
target block: the two blocks act on disjoint qubits apart from the controls, which the target
block only reads, so this is the figure's circuit up to that commutation. -/

/-- The target block: `CNOT ; T† ; CNOT ; T ; CNOT ; T† ; CNOT ; T` on the target line. -/
def targetBlock (c₁ c₂ t : ℕ) : List LowGate :=
  [.CNOT c₂ t, tAdjG t, .CNOT c₁ t, tG t, .CNOT c₂ t, tAdjG t, .CNOT c₁ t, tG t]

/-- The control block: the controlled `S` on `(c₁, c₂)`, three rotations. -/
def ctrlBlock (c₁ c₂ : ℕ) : List LowGate :=
  [tG c₂, .CNOT c₁ c₂, tG c₁, tAdjG c₂, .CNOT c₁ c₂]

/-- Everything between the two Hadamards: the doubly-controlled `Z`. -/
def midGates (c₁ c₂ t : ℕ) : List LowGate := targetBlock c₁ c₂ t ++ ctrlBlock c₁ c₂

/-- The gate list of the ancilla-free Toffoli, first gate first. -/
def ancillaFreeGates (c₁ c₂ t : ℕ) : List LowGate :=
  LowGate.H t :: (midGates c₁ c₂ t ++ [LowGate.H t])

/-- **The ancilla-free seven-T Toffoli** on `(c₁, c₂, t)`. -/
def ancillaFree (c₁ c₂ t : ℕ) : LowGate := gseq (ancillaFreeGates c₁ c₂ t)

/-- The seven odd-quarter angles the circuit rotates by, in circuit order. -/
def anglesAncillaFree : Multiset ℚ := {1/4, 1/4, 1/4, -(1/4), 1/4, -(1/4), -(1/4)}

/-! ### Exact cost -/

theorem allPrim_ancillaFreeGates (c₁ c₂ t : ℕ) : AllPrim (ancillaFreeGates c₁ c₂ t) := by
  intro g hg
  simp only [ancillaFreeGates, midGates, targetBlock, ctrlBlock, tG, tAdjG, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rfl

/-- **Exact rotation multiset**: the seven odd-quarter angles, and nothing else. -/
theorem rotationAngles_ancillaFree (c₁ c₂ t : ℕ) :
    rotationAngles (ancillaFree c₁ c₂ t) = anglesAncillaFree := by
  simp [ancillaFree, ancillaFreeGates, midGates, targetBlock, ctrlBlock, gseq, rotationAngles,
    tG, tAdjG, anglesAncillaFree]

@[simp] theorem card_anglesAncillaFree : Multiset.card anglesAncillaFree = 7 := rfl

/-- **Exactness**: every rotation of the construction is `±π/4`, so the circuit is an exact
Clifford+T circuit — it carries no synthesis error. -/
theorem angles_ancillaFree_quarter (c₁ c₂ t : ℕ) :
    ∀ a ∈ rotationAngles (ancillaFree c₁ c₂ t), a = 1/4 ∨ a = -(1/4) := by
  intro a ha
  rw [rotationAngles_ancillaFree, anglesAncillaFree] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  tauto

/-- **Exact gate counts**: two `H`, six `CNOT`, seven rotations, no `Toffoli`, no scratch. -/
theorem resources_ancillaFree (M : LowGateResourceModel) (c₁ c₂ t : ℕ) :
    LowGate.resources M (ancillaFree c₁ c₂ t) = { h := 2, cnot := 6, rz := 7 } := by
  simp [ancillaFree, ancillaFreeGates, midGates, targetBlock, ctrlBlock, gseq, LowGate.resources,
    GateResources.seq, tG, tAdjG]

/-- **Exact Toffoli count**: the construction has none. -/
theorem toffoliCount_ancillaFree (m : NegationMethod) (c₁ c₂ t : ℕ) :
    toffoliCount m (.unitary (ancillaFree c₁ c₂ t)) = 0 := by
  simp [toffoliCount, resourcesM, resources_ancillaFree]

/-- **Exact wires**: the three qubits of the gate, and nothing else. -/
theorem usedQubits_ancillaFree (c₁ c₂ t : ℕ) :
    (ancillaFree c₁ c₂ t).usedQubits = {c₁, c₂, t} := by
  rw [ancillaFree, usedQubits_gseq]
  ext x
  simp [ancillaFreeGates, midGates, targetBlock, ctrlBlock, usedL, LowGate.usedQubits, tG, tAdjG]

theorem usedL_ancillaFreeGates_subset {c₁ c₂ t : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) : usedL (ancillaFreeGates c₁ c₂ t) ⊆ L := by
  rw [← usedQubits_gseq, ← ancillaFree, usedQubits_ancillaFree]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- **Exact peak**: a dirty-target Toffoli allocates nothing, so its peak is the live set. -/
theorem peak_ancillaFree (m : NegationMethod) {c₁ c₂ t : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L)
    (h2 : c₂ ∈ L) (ht : t ∈ L) :
    LowGate.peakQubitsFor m (ancillaFree c₁ c₂ t) L = L.card :=
  peak_gseq (allPrim_ancillaFreeGates c₁ c₂ t) m true (usedL_ancillaFreeGates_subset h1 h2 ht)

theorem after_ancillaFree {c₁ c₂ t : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) :
    QubitCount.after (ancillaFree c₁ c₂ t) true L = L :=
  after_gseq (allPrim_ancillaFreeGates c₁ c₂ t) true (usedL_ancillaFreeGates_subset h1 h2 ht)

/-- **Well-formed walk**: every gate acts on a live qubit, so the peak is a qubit count. -/
theorem wf_ancillaFree {c₁ c₂ t : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) :
    QubitCount.WellFormed (ancillaFree c₁ c₂ t) true L :=
  wf_gseq (allPrim_ancillaFreeGates c₁ c₂ t) true (usedL_ancillaFreeGates_subset h1 h2 ht)

/-! ### Exact construction -/

section Construction

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem evalL_targetBlock {c₁ c₂ t : ℕ} (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) {A B : Bool}
    {b : qs.Basis} (hA : RegEncoding.bit c₁ b = A) (hB : RegEncoding.bit c₂ b = B)
    (z : ℂ) (v : Bool) :
    LowerGateClass.evalL (gseq (targetBlock c₁ c₂ t)) (z • qs.ket (wset t v b))
      = (z * om (ccPhase A B v)) • qs.ket (wset t v b) := by
  have k1 : ∀ (w : Bool), cnotBasis c₁ t (wset t w b) = wset t (xor A w) b := by
    intro w
    rw [cnotBasis_eq_wset h1t, bit_wset_ne h1t, bit_wset_self, wset_wset, hA]
  have k2 : ∀ (w : Bool), cnotBasis c₂ t (wset t w b) = wset t (xor B w) b := by
    intro w
    rw [cnotBasis_eq_wset h2t, bit_wset_ne h2t, bit_wset_self, wset_wset, hB]
  cases A <;> cases B <;> cases v <;>
    simp only [targetBlock, tG, tAdjG, evalL_gseq_cons, evalL_gseq_nil, evalL_CNOT_smul,
      evalL_Phase_smul, k1, k2, bit_wset_self, Bool.xor_false, Bool.xor_true, Bool.false_xor,
      Bool.true_xor, Bool.not_false, Bool.not_true, if_true, if_false, ccPhase, om_mul_om] <;>
    norm_num

theorem evalL_ctrlBlock {c₁ c₂ : ℕ} (h12 : c₁ ≠ c₂) {A B : Bool} {s : qs.Basis}
    (hA : RegEncoding.bit c₁ s = A) (hB : RegEncoding.bit c₂ s = B) (z : ℂ) :
    LowerGateClass.evalL (gseq (ctrlBlock c₁ c₂)) (z • qs.ket s)
      = (z * om (ctrlPhase A B)) • qs.ket s := by
  have k0 : cnotBasis c₁ c₂ s = wset c₂ (xor A B) s := by
    rw [cnotBasis_eq_wset h12, hA, hB]
  have k1 : ∀ (w : Bool), cnotBasis c₁ c₂ (wset c₂ w s) = wset c₂ (xor A w) s := by
    intro w
    rw [cnotBasis_eq_wset h12, bit_wset_ne h12, bit_wset_self, wset_wset, hA]
  have hb : wset c₂ B s = s := wset_eq_self hB
  have h1 : ∀ (w : Bool), RegEncoding.bit c₁ (wset c₂ w s) = A := by
    intro w; rw [bit_wset_ne h12, hA]
  cases A <;> cases B <;>
    simp only [ctrlBlock, tG, tAdjG, evalL_gseq_cons, evalL_gseq_nil, evalL_CNOT_smul,
      evalL_Phase_smul, k0, k1, h1, hA, hB, hb, bit_wset_self, Bool.xor_false, Bool.xor_true,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, if_true, if_false,
      ctrlPhase, om_mul_om] <;>
    norm_num

/-- The middle of the circuit is diagonal: it is the doubly-controlled `Z` on `(c₁, c₂, t)`. -/
theorem evalL_mid {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) {A B : Bool}
    {b : qs.Basis} (hA : RegEncoding.bit c₁ b = A) (hB : RegEncoding.bit c₂ b = B)
    (z : ℂ) (v : Bool) :
    LowerGateClass.evalL (gseq (midGates c₁ c₂ t)) (z • qs.ket (wset t v b))
      = (z * (if A && B && v then -1 else 1)) • qs.ket (wset t v b) := by
  have hA' : RegEncoding.bit c₁ (wset t v b) = A := by rw [bit_wset_ne h1t, hA]
  have hB' : RegEncoding.bit c₂ (wset t v b) = B := by rw [bit_wset_ne h2t, hB]
  rw [midGates, evalL_gseq_append, evalL_targetBlock h1t h2t hA hB,
    evalL_ctrlBlock h12 hA' hB', mul_assoc, om_add]
  cases A <;> cases B <;> cases v <;> norm_num [ccPhase, ctrlPhase]

/-- **The exact construction**: at every `LowerGateClass`, on every basis ket and with the
target in any (dirty) state, the circuit acts as the library's primitive `LowGate.Toffoli`. -/
theorem evalL_ancillaFree_ket_of {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    {A B x : Bool} {b : qs.Basis} (hA : RegEncoding.bit c₁ b = A) (hB : RegEncoding.bit c₂ b = B)
    (hx : RegEncoding.bit t b = x) :
    LowerGateClass.evalL (ancillaFree c₁ c₂ t) (qs.ket b)
      = LowerGateClass.evalL (LowGate.Toffoli c₁ c₂ t) (qs.ket b) := by
  have hmid : ∀ (v : Bool),
      LowerGateClass.evalL (gseq (midGates c₁ c₂ t)) (qs.ket (wset t v b))
        = ((if A && B && v then -1 else 1 : ℂ)) • qs.ket (wset t v b) := by
    intro v
    have := evalL_mid h12 h1t h2t hA hB 1 v
    rwa [one_smul, one_mul] at this
  have hsum : LowerGateClass.evalL (gseq (midGates c₁ c₂ t))
        (qs.ket (wset t false b)
          + ((if x then (-1 : ℂ) else 1)) • qs.ket (wset t true b))
      = ((if A && B && false then -1 else 1 : ℂ)) • qs.ket (wset t false b)
        + ((if x then (-1 : ℂ) else 1) * (if A && B && true then -1 else 1 : ℂ))
            • qs.ket (wset t true b) := by
    rw [LowerGateClass.evalL_add, LowerGateClass.evalL_smul, hmid false, hmid true, smul_smul]
  rw [LowerGateClass.evalL_Toffoli_ket, toffoliBasis_eq_wset h12 h1t h2t, hA, hB, hx]
  calc LowerGateClass.evalL (ancillaFree c₁ c₂ t) (qs.ket b)
      = LowerGateClass.evalL (LowGate.H t)
          (LowerGateClass.evalL (gseq (midGates c₁ c₂ t))
            (LowerGateClass.evalL (LowGate.H t) (qs.ket b))) := by
        simp [ancillaFree, ancillaFreeGates, evalL_gseq_append]
    _ = LowerGateClass.evalL (LowGate.H t)
          (((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            (((if A && B && false then -1 else 1 : ℂ)) • qs.ket (wset t false b)
              + ((if x then (-1 : ℂ) else 1) * (if A && B && true then -1 else 1 : ℂ))
                  • qs.ket (wset t true b))) := by
        rw [evalL_H_wset, hx, LowerGateClass.evalL_smul, hsum]
    _ = _ := by
        rw [evalL_H_two]
        cases A <;> cases B <;> cases x <;> norm_num

/-- The exact construction, with the bits left implicit. -/
theorem evalL_ancillaFree_ket {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (b : qs.Basis) :
    LowerGateClass.evalL (ancillaFree c₁ c₂ t) (qs.ket b)
      = LowerGateClass.evalL (LowGate.Toffoli c₁ c₂ t) (qs.ket b) :=
  evalL_ancillaFree_ket_of h12 h1t h2t rfl rfl rfl

end Construction

/-! ### The node contract -/

/-- The node contract of the ancilla-free seven-T Toffoli, run from the live set `L`: no
allocation, no Toffoli, seven odd-quarter rotations, exact phase, coherent, adjointable. -/
def contractAncillaFree (E : CostEnv) (c₁ c₂ t : ℕ) (L : Finset ℕ) : CoreContract where
  den := .unitary (ancillaFree c₁ c₂ t)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (ancillaFree c₁ c₂ t)) L'
  toffoli := 0
  rotations := anglesAncillaFree
  tExact := E.tOfToffoli * 0 + (anglesAncillaFree.map E.tOfAngle).sum
  err := []

/-- **The validator obligation.** The contract is true of its own construction: exact cost,
exact peak, exact live sets, clean, coherent, adjointable, well formed. -/
theorem honours_contractAncillaFree (E : CostEnv) {c₁ c₂ t : ℕ} {L : Finset ℕ}
    (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L)
    (hE : E.errSound [] (.unitary (ancillaFree c₁ c₂ t))) :
    Honours E (contractAncillaFree E c₁ c₂ t L) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCount_ancillaFree _ _ _ _).symm
      texact_eq := by
        simp [contractAncillaFree, CoreContract.cost, rotationAnglesM,
          rotationAngles_ancillaFree]
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := after_ancillaFree h1 h2 ht
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := wf_ancillaFree h1 h2 ht

/-- The peak the contract claims is the live set it is entered with: a dirty-target Toffoli
borrows nothing. -/
theorem peak_contractAncillaFree (E : CostEnv) {c₁ c₂ t : ℕ} {L : Finset ℕ}
    (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) :
    (contractAncillaFree E c₁ c₂ t L).cost.peakQubits = L.card :=
  peak_ancillaFree E.negation h1 h2 ht

/-- **Exactly seven T**: under a cost environment that charges one T per odd-quarter rotation,
the T charge of the `ancilla_free_7t` variant is seven, and its Toffoli charge is zero. -/
theorem tExact_contractAncillaFree (E : CostEnv) (h : E.tOfAngle (1/4) = 1) (c₁ c₂ t : ℕ)
    (L : Finset ℕ) : (contractAncillaFree E c₁ c₂ t L).tExact = 7 := by
  have hneg : E.tOfAngle (-(1/4)) = 1 := by rw [E.tOfAngle_neg]; exact h
  have h4 : E.tOfAngle (4⁻¹ : ℚ) = 1 := by simpa using h
  have hneg4 : E.tOfAngle (-4⁻¹ : ℚ) = 1 := by simpa using hneg
  simp [contractAncillaFree, anglesAncillaFree, h4, hneg4]
  norm_num

/-! ## B. The four-T logical AND (Gidney, arXiv:1709.06648, Fig. 2)

`andCompute c₁ c₂ h` writes `c₁ ∧ c₂` onto a helper qubit `h` that is known to be `|0⟩` — the
helper a caller allocates with `LowGate.zeroExtend r 1`. It costs four odd-quarter rotations,
one `S` (Clifford), two `H` and six `CNOT`. The two inner `CNOT` pairs that write and restore
the controls are grouped here, which is the figure's circuit up to the commutation of gates on
the two control lines. -/

/-- Everything between the two Hadamards of the AND. -/
def andMid (c₁ c₂ h : ℕ) : List LowGate :=
  [tG h, .CNOT c₁ h, .CNOT c₂ h,
   .CNOT h c₁, tAdjG c₁, .CNOT h c₁,
   .CNOT h c₂, tAdjG c₂, .CNOT h c₂, tG h]

/-- The gate list of the four-T AND, first gate first. -/
def andGates (c₁ c₂ h : ℕ) : List LowGate :=
  LowGate.H h :: (andMid c₁ c₂ h ++ [LowGate.H h, sG h])

/-- **The four-T logical AND** of `(c₁, c₂)` onto the clean helper `h`. -/
def andCompute (c₁ c₂ h : ℕ) : LowGate := gseq (andGates c₁ c₂ h)

/-- The five angles the AND rotates by: four odd quarters and one `S`. -/
def anglesAnd : Multiset ℚ := {1/4, -(1/4), -(1/4), 1/4, 1/2}

/-! ### Exact cost of the AND -/

theorem allPrim_andGates (c₁ c₂ h : ℕ) : AllPrim (andGates c₁ c₂ h) := by
  intro g hg
  simp only [andGates, andMid, tG, tAdjG, sG, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-- **Exact rotation multiset** of the AND. -/
theorem rotationAngles_andCompute (c₁ c₂ h : ℕ) :
    rotationAngles (andCompute c₁ c₂ h) = anglesAnd := by
  simp [andCompute, andGates, andMid, gseq, rotationAngles, tG, tAdjG, sG, anglesAnd]

/-- **Exactness**: every rotation of the AND is `±π/4` or the Clifford `π/2`. -/
theorem angles_andCompute_quarter (c₁ c₂ h : ℕ) :
    ∀ a ∈ rotationAngles (andCompute c₁ c₂ h), a = 1/4 ∨ a = -(1/4) ∨ a = 1/2 := by
  intro a ha
  rw [rotationAngles_andCompute, anglesAnd] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  tauto

/-- **Exact gate counts** of the AND: two `H`, six `CNOT`, five rotations, no `Toffoli`. -/
theorem resources_andCompute (M : LowGateResourceModel) (c₁ c₂ h : ℕ) :
    LowGate.resources M (andCompute c₁ c₂ h) = { h := 2, cnot := 6, rz := 5 } := by
  simp [andCompute, andGates, andMid, gseq, LowGate.resources, GateResources.seq, tG, tAdjG, sG]

theorem toffoliCount_andCompute (m : NegationMethod) (c₁ c₂ h : ℕ) :
    toffoliCount m (.unitary (andCompute c₁ c₂ h)) = 0 := by
  simp [toffoliCount, resourcesM, resources_andCompute]

/-- **Exact wires** of the AND: the two controls and the helper. -/
theorem usedQubits_andCompute (c₁ c₂ h : ℕ) :
    (andCompute c₁ c₂ h).usedQubits = {c₁, c₂, h} := by
  rw [andCompute, usedQubits_gseq]
  ext x
  simp [andGates, andMid, usedL, LowGate.usedQubits, tG, tAdjG, sG]
  tauto

theorem usedL_andGates_subset {c₁ c₂ h : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (hh : h ∈ L) : usedL (andGates c₁ c₂ h) ⊆ L := by
  rw [← usedQubits_gseq, ← andCompute, usedQubits_andCompute]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- **Exact peak** of the AND, from a live set that already holds the helper. -/
theorem peak_andCompute (m : NegationMethod) {c₁ c₂ h : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L)
    (h2 : c₂ ∈ L) (hh : h ∈ L) : LowGate.peakQubitsFor m (andCompute c₁ c₂ h) L = L.card :=
  peak_gseq (allPrim_andGates c₁ c₂ h) m true (usedL_andGates_subset h1 h2 hh)

theorem after_andCompute {c₁ c₂ h : ℕ} {L : Finset ℕ} (d : Bool) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (hh : h ∈ L) : QubitCount.after (andCompute c₁ c₂ h) d L = L :=
  after_gseq (allPrim_andGates c₁ c₂ h) d (usedL_andGates_subset h1 h2 hh)

theorem wf_andCompute {c₁ c₂ h : ℕ} {L : Finset ℕ} (d : Bool) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (hh : h ∈ L) : QubitCount.WellFormed (andCompute c₁ c₂ h) d L :=
  wf_gseq (allPrim_andGates c₁ c₂ h) d (usedL_andGates_subset h1 h2 hh)

/-! ### Exact construction of the AND -/

section AndConstruction

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem evalL_andMid {c₁ c₂ h : ℕ} (h12 : c₁ ≠ c₂) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h)
    {A B : Bool} {b : qs.Basis} (hA : RegEncoding.bit c₁ b = A) (hB : RegEncoding.bit c₂ b = B)
    (z : ℂ) (y : Bool) :
    LowerGateClass.evalL (gseq (andMid c₁ c₂ h)) (z • qs.ket (wset h y b))
      = (z * om (ccPhase A B y)) • qs.ket (wset h (xor B (xor A y)) b) := by
  have k1 : ∀ w : Bool, cnotBasis c₁ h (wset h w b) = wset h (xor A w) b := by
    intro w; rw [cnotBasis_eq_wset h1h, bit_wset_ne h1h, bit_wset_self, wset_wset, hA]
  have k2 : ∀ w : Bool, cnotBasis c₂ h (wset h w b) = wset h (xor B w) b := by
    intro w; rw [cnotBasis_eq_wset h2h, bit_wset_ne h2h, bit_wset_self, wset_wset, hB]
  have k3 : ∀ w : Bool, cnotBasis h c₁ (wset h w b) = wset c₁ (xor w A) (wset h w b) := by
    intro w; rw [cnotBasis_eq_wset (Ne.symm h1h), bit_wset_self, bit_wset_ne h1h, hA]
  have k4 : ∀ w u : Bool,
      cnotBasis h c₁ (wset c₁ u (wset h w b)) = wset c₁ (xor w u) (wset h w b) := by
    intro w u
    rw [cnotBasis_eq_wset (Ne.symm h1h), bit_wset_ne (Ne.symm h1h), bit_wset_self,
      bit_wset_self, wset_wset]
  have k5 : ∀ w : Bool, cnotBasis h c₂ (wset h w b) = wset c₂ (xor w B) (wset h w b) := by
    intro w; rw [cnotBasis_eq_wset (Ne.symm h2h), bit_wset_self, bit_wset_ne h2h, hB]
  have k6 : ∀ w u : Bool,
      cnotBasis h c₂ (wset c₂ u (wset h w b)) = wset c₂ (xor w u) (wset h w b) := by
    intro w u
    rw [cnotBasis_eq_wset (Ne.symm h2h), bit_wset_ne (Ne.symm h2h), bit_wset_self,
      bit_wset_self, wset_wset]
  have r1 : ∀ w : Bool, wset c₁ A (wset h w b) = wset h w b := fun w =>
    wset_eq_self (by rw [bit_wset_ne h1h, hA])
  have r2 : ∀ w : Bool, wset c₂ B (wset h w b) = wset h w b := fun w =>
    wset_eq_self (by rw [bit_wset_ne h2h, hB])
  have p1 : ∀ w : Bool, RegEncoding.bit c₁ (wset h w b) = A := fun w => by
    rw [bit_wset_ne h1h, hA]
  have p2 : ∀ w : Bool, RegEncoding.bit c₂ (wset h w b) = B := fun w => by
    rw [bit_wset_ne h2h, hB]
  cases A <;> cases B <;> cases y <;>
    simp only [andMid, tG, tAdjG, evalL_gseq_cons, evalL_gseq_nil, evalL_CNOT_smul,
      evalL_Phase_smul, k1, k2, k3, k4, k5, k6, r1, r2, p1, p2, bit_wset_self, Bool.xor_false,
      Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      if_true, if_false, ccPhase, Bool.and_self, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, om_mul_om] <;>
    norm_num

/-- The Hadamard on a two-ket superposition, with the kets in the other order. -/
theorem evalL_H_two' (q : ℕ) (b : qs.Basis) (z₀ z₁ : ℂ) :
    LowerGateClass.evalL (LowGate.H q)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) • (z₁ • qs.ket (wset q true b)
          + z₀ • qs.ket (wset q false b)))
      = ((1 / 2 : ℂ) * (z₀ + z₁)) • qs.ket (wset q false b)
        + ((1 / 2 : ℂ) * (z₀ - z₁)) • qs.ket (wset q true b) := by
  rw [add_comm (z₁ • qs.ket (wset q true b)) (z₀ • qs.ket (wset q false b))]
  exact evalL_H_two q b z₀ z₁

/-- `S` on a two-ket superposition of the qubit it acts on. -/
theorem evalL_S_two (q : ℕ) (b : qs.Basis) (z₀ z₁ : ℂ) :
    LowerGateClass.evalL (sG q)
        (z₀ • qs.ket (wset q false b) + z₁ • qs.ket (wset q true b))
      = z₀ • qs.ket (wset q false b) + (z₁ * Complex.I) • qs.ket (wset q true b) := by
  rw [LowerGateClass.evalL_add, sG, evalL_Phase_smul, evalL_Phase_smul, bit_wset_self,
    bit_wset_self, om_half]
  simp

/-- **The exact construction of the AND**: on a helper known to be `|0⟩`, at every
`LowerGateClass`, the circuit writes `c₁ ∧ c₂` onto the helper and leaves the controls alone,
with no residual phase. -/
theorem evalL_andCompute_ket_of {c₁ c₂ h : ℕ} (h12 : c₁ ≠ c₂) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h)
    {A B : Bool} {b : qs.Basis} (hA : RegEncoding.bit c₁ b = A) (hB : RegEncoding.bit c₂ b = B)
    (hh : RegEncoding.bit h b = false) :
    LowerGateClass.evalL (andCompute c₁ c₂ h) (qs.ket b) = qs.ket (wset h (A && B) b) := by
  have hH : LowerGateClass.evalL (LowGate.H h) (qs.ket b)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) • ((1 : ℂ) • qs.ket (wset h false b)
          + (1 : ℂ) • qs.ket (wset h true b)) := by
    rw [evalL_H_wset, hh]
    simp
  have hstep : LowerGateClass.evalL (gseq (andMid c₁ c₂ h))
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) • ((1 : ℂ) • qs.ket (wset h false b)
          + (1 : ℂ) • qs.ket (wset h true b)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (((1 : ℂ) * om (ccPhase A B false)) • qs.ket (wset h (xor B (xor A false)) b)
            + ((1 : ℂ) * om (ccPhase A B true)) • qs.ket (wset h (xor B (xor A true)) b)) := by
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      evalL_andMid h12 h1h h2h hA hB 1 false, evalL_andMid h12 h1h h2h hA hB 1 true]
  have hcirc : LowerGateClass.evalL (andCompute c₁ c₂ h) (qs.ket b)
      = LowerGateClass.evalL (sG h) (LowerGateClass.evalL (LowGate.H h)
          (LowerGateClass.evalL (gseq (andMid c₁ c₂ h))
            (LowerGateClass.evalL (LowGate.H h) (qs.ket b)))) := by
    simp [andCompute, andGates, evalL_gseq_append]
  rw [hcirc, hH, hstep]
  cases A <;> cases B <;>
    simp only [ccPhase, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
      Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true, if_true, if_false, one_mul, om_zero, om_half, om_neg_half] <;>
    first
      | (rw [evalL_H_two, evalL_S_two]; norm_num [Complex.I_mul_I, om_half, om_neg_half, half_two_I])
      | (rw [evalL_H_two', evalL_S_two]; norm_num [Complex.I_mul_I, om_half, om_neg_half, half_two_I])

/-- The exact construction of the AND, with the control bits left implicit. -/
theorem evalL_andCompute_ket {c₁ c₂ h : ℕ} (h12 : c₁ ≠ c₂) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h)
    {b : qs.Basis} (hh : RegEncoding.bit h b = false) :
    LowerGateClass.evalL (andCompute c₁ c₂ h) (qs.ket b)
      = qs.ket (wset h (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) b) :=
  evalL_andCompute_ket_of h12 h1h h2h rfl rfl hh

end AndConstruction

/-! ## B(iii). The coherent eight-T dirty-target Toffoli (the fallback form)

`coherent8T c₁ c₂ t h` is `andCompute ; CNOT h → t ; andCompute†`: it computes the AND onto the
clean helper `h`, copies it onto the dirty target, and uncomputes the AND coherently. It costs
eight odd-quarter rotations (two `S` angles cancel in the T charge, being Clifford) and keeps
one clean helper live.

**This is the fallback realisation, not the rankable four-T form.** It is what a caller must
use where the gate has to stay measurement-free (coherent control, or an adjoint). The rankable
`clean_helper_4t` form is the measured one below, whose uncompute costs no T. -/

/-- The measurement-free dirty-target Toffoli with one clean helper. -/
def coherent8T (c₁ c₂ t h : ℕ) : LowGate :=
  .seq (andCompute c₁ c₂ h) (.seq (.CNOT h t) (.adj (andCompute c₁ c₂ h)))

/-- **Exact rotation multiset**: the AND's angles and their negations — eight odd quarters and
the two Clifford `±π/2`. -/
theorem rotationAngles_coherent8T (c₁ c₂ t h : ℕ) :
    rotationAngles (coherent8T c₁ c₂ t h) = anglesAnd + anglesAnd.map (fun a => -a) := by
  show rotationAngles (andCompute c₁ c₂ h)
      + (rotationAngles (LowGate.CNOT h t) + (rotationAngles (andCompute c₁ c₂ h)).map _) = _
  rw [rotationAngles_andCompute]
  simp [rotationAngles]

/-- **Exact gate counts**: four `H`, thirteen `CNOT`, ten rotations, no `Toffoli`. -/
theorem resources_coherent8T (M : LowGateResourceModel) (c₁ c₂ t h : ℕ) :
    LowGate.resources M (coherent8T c₁ c₂ t h) = { h := 4, cnot := 13, rz := 10 } := by
  show GateResources.seq (LowGate.resources M (andCompute c₁ c₂ h))
      (GateResources.seq (LowGate.resources M (LowGate.CNOT h t))
        (LowGate.resources M (andCompute c₁ c₂ h))) = _
  rw [resources_andCompute]
  rfl

theorem toffoliCount_coherent8T (m : NegationMethod) (c₁ c₂ t h : ℕ) :
    toffoliCount m (.unitary (coherent8T c₁ c₂ t h)) = 0 := by
  simp [toffoliCount, resourcesM, resources_coherent8T]

theorem after_coherent8T {c₁ c₂ t h : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (hh : h ∈ L) (ht : t ∈ L) : QubitCount.after (coherent8T c₁ c₂ t h) true L = L := by
  show QubitCount.after (.adj (andCompute c₁ c₂ h)) true
      (QubitCount.after (LowGate.CNOT h t) true
        (QubitCount.after (andCompute c₁ c₂ h) true L)) = L
  rw [after_andCompute true h1 h2 hh]
  show QubitCount.after (andCompute c₁ c₂ h) false
      (QubitCount.after (LowGate.CNOT h t) true L) = L
  rw [after_prim (by rfl : isPrim (LowGate.CNOT h t) = true)]
  have hsub : (LowGate.CNOT h t).usedQubits ⊆ L := by
    intro x hx
    simp only [LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Finset.union_eq_left.mpr hsub, after_andCompute false h1 h2 hh]

theorem peak_coherent8T (m : NegationMethod) {c₁ c₂ t h : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L)
    (h2 : c₂ ∈ L) (hh : h ∈ L) (ht : t ∈ L) :
    LowGate.peakQubitsFor m (coherent8T c₁ c₂ t h) L = L.card := by
  have hsub : (LowGate.CNOT h t).usedQubits ⊆ L := by
    intro x hx
    simp only [LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  show max (QubitCount.peak (QubitCount.scratchFor m) (andCompute c₁ c₂ h) true L)
      (max (QubitCount.peak (QubitCount.scratchFor m) (LowGate.CNOT h t) true
          (QubitCount.after (andCompute c₁ c₂ h) true L))
        (QubitCount.peak (QubitCount.scratchFor m) (andCompute c₁ c₂ h) false
          (QubitCount.after (LowGate.CNOT h t) true
            (QubitCount.after (andCompute c₁ c₂ h) true L)))) = L.card
  have hpT : QubitCount.peak (QubitCount.scratchFor m) (andCompute c₁ c₂ h) true L = L.card :=
    peak_gseq (allPrim_andGates c₁ c₂ h) m true (usedL_andGates_subset h1 h2 hh)
  have hpF : QubitCount.peak (QubitCount.scratchFor m) (andCompute c₁ c₂ h) false L = L.card :=
    peak_gseq (allPrim_andGates c₁ c₂ h) m false (usedL_andGates_subset h1 h2 hh)
  rw [after_andCompute true h1 h2 hh, hpT,
    peak_prim (by rfl : isPrim (LowGate.CNOT h t) = true), after_prim
      (by rfl : isPrim (LowGate.CNOT h t) = true), Finset.union_eq_left.mpr hsub, hpF,
    max_self, max_self]

theorem wf_coherent8T {c₁ c₂ t h : ℕ} {L : Finset ℕ} (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (hh : h ∈ L) (ht : t ∈ L) : QubitCount.WellFormed (coherent8T c₁ c₂ t h) true L := by
  have hsub : (LowGate.CNOT h t).usedQubits ⊆ L := by
    intro x hx
    simp only [LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  refine ⟨wf_andCompute true h1 h2 hh, ?_, ?_⟩
  · rw [after_andCompute true h1 h2 hh]
    exact (wf_prim (by rfl : isPrim (LowGate.CNOT h t) = true) true L).mpr hsub
  · rw [after_andCompute true h1 h2 hh, after_prim
      (by rfl : isPrim (LowGate.CNOT h t) = true), Finset.union_eq_left.mpr hsub]
    exact wf_andCompute false h1 h2 hh

section CoherentConstruction

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem wset_comm {p q : ℕ} (hpq : p ≠ q) (v u : Bool) (b : qs.Basis) :
    wset p v (wset q u b) = wset q u (wset p v b) := by
  apply RegEncoding.basis_ext
  intro x
  by_cases hx : x = p
  · subst hx; rw [bit_wset_self, bit_wset_ne hpq, bit_wset_self]
  · by_cases hy : x = q
    · subst hy; rw [bit_wset_ne (Ne.symm hpq), bit_wset_self, bit_wset_self]
    · rw [bit_wset_ne hx, bit_wset_ne hy, bit_wset_ne hy, bit_wset_ne hx]

/-- **The exact construction of the coherent form**: with the helper `|0⟩` on entry, the circuit
acts as the library's primitive `LowGate.Toffoli` on `(c₁, c₂, t)` and returns the helper to
`|0⟩`. -/
theorem evalL_coherent8T_ket {c₁ c₂ t h : ℕ} (h12 : c₁ ≠ c₂) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h)
    (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (hht : h ≠ t) {b : qs.Basis}
    (hh : RegEncoding.bit h b = false) :
    LowerGateClass.evalL (coherent8T c₁ c₂ t h) (qs.ket b)
      = LowerGateClass.evalL (LowGate.Toffoli c₁ c₂ t) (qs.ket b) := by
  have e1 := evalL_andCompute_ket h12 h1h h2h hh
  have e2 : cnotBasis h t (wset h (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) b)
      = wset h (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
          (wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
            (RegEncoding.bit t b)) b) := by
    rw [cnotBasis_eq_wset hht, bit_wset_self, bit_wset_ne (Ne.symm hht),
      wset_comm (Ne.symm hht)]
  have hA2 : RegEncoding.bit c₁ (wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
      (RegEncoding.bit t b)) b) = RegEncoding.bit c₁ b := bit_wset_ne h1t _ _
  have hB2 : RegEncoding.bit c₂ (wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
      (RegEncoding.bit t b)) b) = RegEncoding.bit c₂ b := bit_wset_ne h2t _ _
  have hh2 : RegEncoding.bit h (wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
      (RegEncoding.bit t b)) b) = false := by rw [bit_wset_ne hht]; exact hh
  have e4 := evalL_andCompute_ket_of h12 h1h h2h hA2 hB2 hh2
  have e5 := LowerGateClass.evalL_adj_apply (qs := qs) (andCompute c₁ c₂ h)
    (qs.ket (wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
      (RegEncoding.bit t b)) b))
  rw [e4] at e5
  rw [LowerGateClass.evalL_Toffoli_ket, toffoliBasis_eq_wset h12 h1t h2t]
  simp only [coherent8T, LowerGateClass.evalL_seq]
  rw [e1, LowerGateClass.evalL_CNOT_ket, e2, e5]

end CoherentConstruction

/-! ### Allocating the clean helper -/

/-- Run `g` with one freshly allocated clean helper, released afterwards. -/
def withHelper (r : ExtReg) (g : LowGate) : LowGate :=
  .seq (.zeroExtend r 1) (.seq g (.zeroDealloc r 1))

/-- **The clean-helper dirty-target Toffoli, coherent (eight-T) realisation**, with the helper
allocated and released inside the gate. -/
def cleanHelper8T (r : ExtReg) (c₁ c₂ t h : ℕ) : LowGate :=
  withHelper r (coherent8T c₁ c₂ t h)

theorem after_withHelper {r : ExtReg} {h : ℕ} {L : Finset ℕ} {g : LowGate}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (hg : QubitCount.after g true (insert h L) = insert h L) :
    QubitCount.after (withHelper r g) true L = L := by
  show QubitCount.after (.zeroDealloc r 1) true (QubitCount.after g true
      (QubitCount.after (.zeroExtend r 1) true L)) = L
  have hmove : QubitCount.move true (QubitCount.allocBits r 1) L = insert h L := by
    have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
    rw [halloc, hu, Finset.union_singleton]
  show QubitCount.move false (QubitCount.allocBits r 1)
      (QubitCount.after g true (QubitCount.move true (QubitCount.allocBits r 1) L)) = L
  have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
  rw [hmove, hg, halloc, hs]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx | hx, hne⟩
    · exact absurd hx hne
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩

theorem peak_withHelper (m : NegationMethod) {r : ExtReg} {h : ℕ} {L : Finset ℕ} {g : LowGate}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (hg : QubitCount.after g true (insert h L) = insert h L)
    (hgp : QubitCount.peak (QubitCount.scratchFor m) g true (insert h L)
      = (insert h L).card) :
    LowGate.peakQubitsFor m (withHelper r g) L = L.card + 1 := by
  have hmove : QubitCount.move true (QubitCount.allocBits r 1) L = insert h L := by
    have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
    rw [halloc, hu, Finset.union_singleton]
  have hcard : (insert h L).card = L.card + 1 := Finset.card_insert_of_notMem hnot
  have hdeal : QubitCount.move false (QubitCount.allocBits r 1) (insert h L) = L := by
    have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
    rw [halloc, hs]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩
  show max (max L.card (QubitCount.move true (QubitCount.allocBits r 1) L).card)
      (max (QubitCount.peak (QubitCount.scratchFor m) g true
          (QubitCount.move true (QubitCount.allocBits r 1) L))
        (max (QubitCount.after g true (QubitCount.move true (QubitCount.allocBits r 1) L)).card
          (QubitCount.move false (QubitCount.allocBits r 1)
            (QubitCount.after g true
              (QubitCount.move true (QubitCount.allocBits r 1) L))).card)) = L.card + 1
  rw [hmove, hg, hgp, hcard, hdeal]
  omega

theorem wf_withHelper {r : ExtReg} {h : ℕ} {L : Finset ℕ} {g : LowGate}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (hg : QubitCount.after g true (insert h L) = insert h L)
    (hgw : QubitCount.WellFormed g true (insert h L)) :
    QubitCount.WellFormed (withHelper r g) true L := by
  have hmove : QubitCount.move true (QubitCount.allocBits r 1) L = insert h L := by
    have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
    rw [halloc, hu, Finset.union_singleton]
  refine ⟨?_, ?_, ?_⟩
  · show QubitCount.MoveOK true (QubitCount.allocBits r 1) L
    have hd : QubitCount.MoveOK true ({h} : Finset ℕ) L = Disjoint ({h} : Finset ℕ) L := rfl
    rw [halloc, hd]
    exact Finset.disjoint_singleton_left.mpr hnot
  · show QubitCount.WellFormed g true (QubitCount.move true (QubitCount.allocBits r 1) L)
    rw [hmove]; exact hgw
  · show QubitCount.MoveOK false (QubitCount.allocBits r 1)
      (QubitCount.after g true (QubitCount.move true (QubitCount.allocBits r 1) L))
    have hd : QubitCount.MoveOK false ({h} : Finset ℕ) (insert h L)
        = (({h} : Finset ℕ) ⊆ insert h L) := rfl
    rw [hmove, hg, halloc, hd]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self h L)

/-- **Exact peak of the clean-helper coherent form**: one more qubit than the live set. -/
theorem peak_cleanHelper8T (m : NegationMethod) {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) :
    LowGate.peakQubitsFor m (cleanHelper8T r c₁ c₂ t h) L = L.card + 1 :=
  peak_withHelper m halloc hnot
    (after_coherent8T (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht))
    (peak_coherent8T m (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht))

theorem after_cleanHelper8T {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) : QubitCount.after (cleanHelper8T r c₁ c₂ t h) true L = L :=
  after_withHelper halloc hnot
    (after_coherent8T (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht))

theorem wf_cleanHelper8T {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) : QubitCount.WellFormed (cleanHelper8T r c₁ c₂ t h) true L :=
  wf_withHelper halloc hnot
    (after_coherent8T (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht))
    (wf_coherent8T (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht))

/-! ### The node contracts of the clean-helper forms -/

/-- The node contract of the coherent (eight-T) clean-helper Toffoli, run from the live set `L`
with the helper `h` allocated inside the gate. -/
def contractCoherent8T (E : CostEnv) (r : ExtReg) (c₁ c₂ t h : ℕ) (L : Finset ℕ) : CoreContract where
  den := .unitary (cleanHelper8T r c₁ c₂ t h)
  inLive := L
  outLive := L
  cleanBorrow := 1
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (cleanHelper8T r c₁ c₂ t h)) L'
  toffoli := 0
  rotations := anglesAnd + anglesAnd.map (fun a => -a)
  tExact := E.tOfToffoli * 0 + ((anglesAnd + anglesAnd.map (fun a => -a)).map E.tOfAngle).sum
  err := []

theorem rotationAngles_cleanHelper8T (r : ExtReg) (c₁ c₂ t h : ℕ) :
    rotationAngles (cleanHelper8T r c₁ c₂ t h) = anglesAnd + anglesAnd.map (fun a => -a) := by
  show rotationAngles (LowGate.zeroExtend r 1)
      + (rotationAngles (coherent8T c₁ c₂ t h) + rotationAngles (LowGate.zeroDealloc r 1)) = _
  rw [rotationAngles_coherent8T]
  simp [rotationAngles]

theorem toffoliCount_cleanHelper8T (m : NegationMethod) (r : ExtReg) (c₁ c₂ t h : ℕ) :
    toffoliCount m (.unitary (cleanHelper8T r c₁ c₂ t h)) = 0 := by
  show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) (LowGate.zeroExtend r 1))
      (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) (coherent8T c₁ c₂ t h))
        (LowGate.resources (shorGateResourceModelFor m)
          (LowGate.zeroDealloc r 1)))).toffoli = 0
  rw [resources_coherent8T]
  rfl

/-- **The validator obligation of the coherent clean-helper form.** -/
theorem honours_contractCoherent8T (E : CostEnv) {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) (hE : E.errSound [] (.unitary (cleanHelper8T r c₁ c₂ t h))) :
    Honours E (contractCoherent8T E r c₁ c₂ t h L) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCount_cleanHelper8T _ _ _ _ _ _).symm
      texact_eq := by
        simp [contractCoherent8T, CoreContract.cost, rotationAnglesM,
          rotationAngles_cleanHelper8T]
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := after_cleanHelper8T halloc hnot h1 h2 ht
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := wf_cleanHelper8T halloc hnot h1 h2 ht

/-- **The peak of the coherent clean-helper form**: one qubit more than the live set. -/
theorem peak_contractCoherent8T (E : CostEnv) {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) :
    (contractCoherent8T E r c₁ c₂ t h L).cost.peakQubits = L.card + 1 :=
  peak_cleanHelper8T E.negation halloc hnot h1 h2 ht

/-- **Exactly eight T**: one T per odd-quarter rotation, nothing for the two Clifford `S`
angles. This is the fallback form's charge; the rankable measured form costs four. -/
theorem tExact_contractCoherent8T (E : CostEnv) (hq : E.tOfAngle (1/4) = 1)
    (hs : E.tOfAngle (1/2) = 0) (r : ExtReg) (c₁ c₂ t h : ℕ) (L : Finset ℕ) :
    (contractCoherent8T E r c₁ c₂ t h L).tExact = 8 := by
  have hqn : E.tOfAngle (-(1/4)) = 1 := by rw [E.tOfAngle_neg]; exact hq
  have hsn : E.tOfAngle (-(1/2)) = 0 := by rw [E.tOfAngle_neg]; exact hs
  have h4 : E.tOfAngle (4⁻¹ : ℚ) = 1 := by simpa using hq
  have h4n : E.tOfAngle (-4⁻¹ : ℚ) = 1 := by simpa using hqn
  have h2 : E.tOfAngle (2⁻¹ : ℚ) = 0 := by simpa using hs
  have h2n : E.tOfAngle (-2⁻¹ : ℚ) = 0 := by simpa using hsn
  simp [contractCoherent8T, anglesAnd, h4, h4n, h2, h2n]
  norm_num

/-! ## B(ii). The measured four-T dirty-target Toffoli (`clean_helper_4t`)

The AND is computed once (four T) and uncomputed by measurement: `H` on the helper, a
measurement that resets it to `|0⟩`, and a Clifford `CZ` on the two controls iff the outcome is
`1` (Gidney, arXiv:1709.06648, Fig. 3, after Jones, arXiv:1212.5069). The uncompute costs no T,
so the gate costs **four T, one measurement and one clean helper** — this is the rankable
`clean_helper_4t` form.

Measurement puts the construction outside `Shor.LowGate`, so it is written in the library's
existing extended language `Shor.VE2.MLowGateX` through `Construct/MeasuredX.lean`: the
correction is `X.condOnLast`, the only record-controlled shape used here. -/

section Measured

open Shor.VE2 ForShor.Lowering.Construct.X

/-- Clifford `CZ` on `(c₁, c₂)`: `H ; CNOT ; H`. No rotation, no T. -/
def czGate (c₁ c₂ : ℕ) : LowGate := gseq [LowGate.H c₂, LowGate.CNOT c₁ c₂, LowGate.H c₂]

/-- The unitary tail that copies the AND onto the dirty target and rotates the helper into the
measurement basis. -/
def copyGates (t h : ℕ) : List LowGate := [LowGate.CNOT h t, LowGate.H h]

/-- **The rankable four-T dirty-target Toffoli**: compute the AND onto a fresh clean helper,
copy it onto the target, and uncompute the AND by measurement. -/
def measured (r : ExtReg) (c₁ c₂ t h : ℕ) : MLowGateX :=
  .seq (.unitary (LowGate.zeroExtend r 1))
    (.seq (.unitary (andCompute c₁ c₂ h))
      (.seq (.unitary (gseq (copyGates t h)))
        (.seq (.measureReset h)
          (.seq (condOnLast (czGate c₁ c₂)) (.unitary (LowGate.zeroDealloc r 1))))))

theorem allPrim_czGates (c₁ c₂ : ℕ) :
    AllPrim [LowGate.H c₂, LowGate.CNOT c₁ c₂, LowGate.H c₂] := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

theorem allPrim_copyGates (t h : ℕ) : AllPrim (copyGates t h) := by
  intro g hg
  simp only [copyGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> rfl

@[simp] theorem rotationAngles_czGate (c₁ c₂ : ℕ) : rotationAngles (czGate c₁ c₂) = 0 := rfl

@[simp] theorem rotationAngles_copyGates (t h : ℕ) :
    rotationAngles (gseq (copyGates t h)) = 0 := rfl

/-- **Exact rotation multiset of the measured form**: the AND's four odd quarters and its `S`,
and nothing else — the measured uncompute is Clifford. -/
theorem rotationAnglesX_measured (r : ExtReg) (c₁ c₂ t h : ℕ) :
    rotationAnglesX (measured r c₁ c₂ t h) = anglesAnd := by
  simp [measured, rotationAnglesX, rotationAngles_andCompute, rotationAngles]

/-- **Exact Toffoli count of the measured form**: none. -/
theorem toffoliCountX_measured (m : NegationMethod) (r : ExtReg) (c₁ c₂ t h : ℕ) :
    toffoliCountX m (measured r c₁ c₂ t h) = 0 := by
  show (GateResources.seq _ (GateResources.seq
      (LowGate.resources (shorGateResourceModelFor m) (andCompute c₁ c₂ h)) _)).toffoli = 0
  rw [resources_andCompute]
  rfl

/-- **Exactly one measurement.** -/
@[simp] theorem measCount_measured (r : ExtReg) (c₁ c₂ t h : ℕ) :
    measCount (measured r c₁ c₂ t h) = 1 := rfl

/-- The measured form has the `condOnLast` shape MeasuredX requires. -/
theorem shapedX_measured (r : ExtReg) (c₁ c₂ t h : ℕ) : ShapedX (measured r c₁ c₂ t h) :=
  ⟨trivial, trivial, trivial, trivial, shapedX_condOnLast _, trivial⟩

/-- It is not coherent: it contains a measurement, so it carries no controlled form. -/
@[simp] theorem coherentX_measured (r : ExtReg) (c₁ c₂ t h : ℕ) :
    coherentX (measured r c₁ c₂ t h) = false := rfl

section Walks

variable {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}

theorem usedL_czGates_subset (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) :
    usedL [LowGate.H c₂, LowGate.CNOT c₁ c₂, LowGate.H c₂] ⊆ L := by
  intro x hx
  by_cases hx2 : x = c₂
  · exact hx2 ▸ h2
  · by_cases hx1 : x = c₁
    · exact hx1 ▸ h1
    · exact absurd hx (by simp [usedL, LowGate.usedQubits, hx1, hx2])

theorem usedL_copyGates_subset (ht : t ∈ L) (hh : h ∈ L) : usedL (copyGates t h) ⊆ L := by
  intro x hx
  by_cases hxt : x = t
  · exact hxt ▸ ht
  · by_cases hxh : x = h
    · exact hxh ▸ hh
    · exact absurd hx (by simp [copyGates, usedL, LowGate.usedQubits, hxt, hxh])

/-- **Exact live set after the measured form**: the helper is returned, so the live set is the
one the gate was entered with. -/
theorem afterX_measured (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) : afterX (measured r c₁ c₂ t h) L = L := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hAnd : QubitCount.after (andCompute c₁ c₂ h) true (insert h L) = insert h L :=
    after_andCompute true (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hin
  have hCopy : QubitCount.after (gseq (copyGates t h)) true (insert h L) = insert h L :=
    after_gseq (allPrim_copyGates t h) true
      (usedL_copyGates_subset (Finset.mem_insert_of_mem ht) hin)
  have hCz : QubitCount.after (czGate c₁ c₂) true (insert h L) = insert h L :=
    after_gseq (allPrim_czGates c₁ c₂) true
      (usedL_czGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
  have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
  have hdeal : QubitCount.after (LowGate.zeroDealloc r 1) true (insert h L) = L := by
    show QubitCount.move false (QubitCount.allocBits r 1) (insert h L) = L
    rw [halloc, hs]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩
  show afterX (.unitary (LowGate.zeroDealloc r 1))
      (afterX (condOnLast (czGate c₁ c₂))
        (afterX (.measureReset h)
          (afterX (.unitary (gseq (copyGates t h)))
            (afterX (.unitary (andCompute c₁ c₂ h))
              (afterX (.unitary (LowGate.zeroExtend r 1)) L))))) = L
  show QubitCount.after (LowGate.zeroDealloc r 1) true
      (QubitCount.after (czGate c₁ c₂) true
        (insert h (QubitCount.after (gseq (copyGates t h)) true
          (QubitCount.after (andCompute c₁ c₂ h) true
            (QubitCount.after (LowGate.zeroExtend r 1) true L))))) = L
  rw [hmove, hAnd, hCopy, Finset.insert_eq_self.mpr hin, hCz, hdeal]

/-- **Exact peak of the measured form**: one clean helper live during the gate. -/
theorem peakX_measured (m : NegationMethod) (halloc : QubitCount.allocBits r 1 = {h})
    (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) :
    peakX m (measured r c₁ c₂ t h) L = L.card + 1 := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hcard : (insert h L).card = L.card + 1 := Finset.card_insert_of_notMem hnot
  have hAnd : QubitCount.after (andCompute c₁ c₂ h) true (insert h L) = insert h L :=
    after_andCompute true (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hin
  have hCopy : QubitCount.after (gseq (copyGates t h)) true (insert h L) = insert h L :=
    after_gseq (allPrim_copyGates t h) true
      (usedL_copyGates_subset (Finset.mem_insert_of_mem ht) hin)
  have hCz : QubitCount.after (czGate c₁ c₂) true (insert h L) = insert h L :=
    after_gseq (allPrim_czGates c₁ c₂) true
      (usedL_czGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
  have hpAnd : QubitCount.peak (QubitCount.scratchFor m) (andCompute c₁ c₂ h) true (insert h L)
      = (insert h L).card :=
    peak_gseq (allPrim_andGates c₁ c₂ h) m true
      (usedL_andGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hin)
  have hpCopy : QubitCount.peak (QubitCount.scratchFor m) (gseq (copyGates t h)) true
      (insert h L) = (insert h L).card :=
    peak_gseq (allPrim_copyGates t h) m true
      (usedL_copyGates_subset (Finset.mem_insert_of_mem ht) hin)
  have hpCz : QubitCount.peak (QubitCount.scratchFor m) (czGate c₁ c₂) true (insert h L)
      = (insert h L).card :=
    peak_gseq (allPrim_czGates c₁ c₂) m true
      (usedL_czGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
  have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
  have hdealm : QubitCount.move false (QubitCount.allocBits r 1) (insert h L) = L := by
    rw [halloc, hs]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩
  have hpAlloc : QubitCount.peak (QubitCount.scratchFor m) (LowGate.zeroExtend r 1) true L
      = max L.card (insert h L).card := by
    show max L.card (QubitCount.move true (QubitCount.allocBits r 1) L).card = _
    rw [halloc, hu, Finset.union_singleton]
  have hpDeal : QubitCount.peak (QubitCount.scratchFor m) (LowGate.zeroDealloc r 1) true
      (insert h L) = max (insert h L).card L.card := by
    show max (insert h L).card
      (QubitCount.move false (QubitCount.allocBits r 1) (insert h L)).card = _
    rw [hdealm]
  simp only [measured, peakX, afterX, MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after,
    LowGate.peakQubitsFor, peakX_condOnLast, afterX_condOnLast]
  rw [hmove, hAnd, hCopy, Finset.insert_eq_self.mpr hin, hCz, hpAlloc, hpDeal, hpAnd, hpCopy,
    hpCz, hcard]
  omega

/-- **Well-formed walk of the measured form.** -/
theorem wfX_measured (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (h1 : c₁ ∈ L) (h2 : c₂ ∈ L) (ht : t ∈ L) : wfX (measured r c₁ c₂ t h) L := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hAnd : QubitCount.after (andCompute c₁ c₂ h) true (insert h L) = insert h L :=
    after_andCompute true (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hin
  have hCopy : QubitCount.after (gseq (copyGates t h)) true (insert h L) = insert h L :=
    after_gseq (allPrim_copyGates t h) true
      (usedL_copyGates_subset (Finset.mem_insert_of_mem ht) hin)
  have hCz : QubitCount.after (czGate c₁ c₂) true (insert h L) = insert h L :=
    after_gseq (allPrim_czGates c₁ c₂) true
      (usedL_czGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
  refine ⟨?_, ?_, ?_, trivial, ?_, ?_⟩
  · have hd : QubitCount.MoveOK true ({h} : Finset ℕ) L = Disjoint ({h} : Finset ℕ) L := rfl
    show QubitCount.MoveOK true (QubitCount.allocBits r 1) L
    rw [halloc, hd]
    exact Finset.disjoint_singleton_left.mpr hnot
  · show QubitCount.WellFormed (andCompute c₁ c₂ h) true
      (QubitCount.after (LowGate.zeroExtend r 1) true L)
    rw [hmove]
    exact wf_andCompute true (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hin
  · show QubitCount.WellFormed (gseq (copyGates t h)) true
      (QubitCount.after (andCompute c₁ c₂ h) true
        (QubitCount.after (LowGate.zeroExtend r 1) true L))
    rw [hmove, hAnd]
    exact wf_gseq (allPrim_copyGates t h) true
      (usedL_copyGates_subset (Finset.mem_insert_of_mem ht) hin)
  · show QubitCount.WellFormed (czGate c₁ c₂) true
      (insert h (QubitCount.after (gseq (copyGates t h)) true
        (QubitCount.after (andCompute c₁ c₂ h) true
          (QubitCount.after (LowGate.zeroExtend r 1) true L))))
    rw [hmove, hAnd, hCopy, Finset.insert_eq_self.mpr hin]
    exact wf_gseq (allPrim_czGates c₁ c₂) true
      (usedL_czGates_subset (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2))
  · have hd : QubitCount.MoveOK false ({h} : Finset ℕ) (insert h L)
        = (({h} : Finset ℕ) ⊆ insert h L) := rfl
    show QubitCount.MoveOK false (QubitCount.allocBits r 1)
      (QubitCount.after (czGate c₁ c₂) true
        (insert h (QubitCount.after (gseq (copyGates t h)) true
          (QubitCount.after (andCompute c₁ c₂ h) true
            (QubitCount.after (LowGate.zeroExtend r 1) true L)))))
    rw [hmove, hAnd, hCopy, Finset.insert_eq_self.mpr hin, hCz, halloc, hd]
    exact Finset.singleton_subset_iff.mpr hin

end Walks

/-- The node contract of the rankable four-T dirty-target Toffoli: one clean helper, one
measurement, four odd-quarter rotations and one Clifford `S`, no Toffoli, not coherent. -/
def contractMeasured (E : CostEnvX) (r : ExtReg) (c₁ c₂ t h : ℕ) (L : Finset ℕ) :
    CoreContractX where
  den := measured r c₁ c₂ t h
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (measured r c₁ c₂ t h) L'
  toffoli := 0
  measurements := 1
  tExact := E.tOfToffoli * 0 + (anglesAnd.map E.tOfAngle).sum
  err := []

/-- **The validator obligation of the measured four-T form.** -/
theorem honoursX_contractMeasured (E : CostEnvX) {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) (hE : E.errSoundX [] (measured r c₁ c₂ t h)) :
    HonoursX E (contractMeasured E r c₁ c₂ t h L) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCountX_measured _ _ _ _ _ _).symm
      texact_eq := by
        simp [contractMeasured, CoreContractX.cost, rotationAnglesX_measured]
      err_sound := hE }
  peak_def := fun _ => rfl
  meas_eq := (measCount_measured r c₁ c₂ t h).symm
  live_out := afterX_measured halloc hnot h1 h2 ht
  coherent_spec := fun hc => absurd hc (by simp [contractMeasured])
  clean_spec := fun _ => rfl
  wf_den := wfX_measured halloc hnot h1 h2 ht
  shaped := shapedX_measured r c₁ c₂ t h

/-- **The peak of the measured form**: one clean helper above the live set. -/
theorem peak_contractMeasured (E : CostEnvX) {r : ExtReg} {c₁ c₂ t h : ℕ} {L : Finset ℕ}
    (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L) (h1 : c₁ ∈ L) (h2 : c₂ ∈ L)
    (ht : t ∈ L) : (contractMeasured E r c₁ c₂ t h L).cost.peakQubits = L.card + 1 :=
  peakX_measured E.negation halloc hnot h1 h2 ht

/-- **Exactly four T**: one T per odd-quarter rotation and nothing for the Clifford `S`, so the
rankable `clean_helper_4t` variant charges four T and one clean helper. -/
theorem tExact_contractMeasured (E : CostEnvX) (hq : E.tOfAngle (1/4) = 1)
    (hs : E.tOfAngle (1/2) = 0) (r : ExtReg) (c₁ c₂ t h : ℕ) (L : Finset ℕ) :
    (contractMeasured E r c₁ c₂ t h L).tExact = 4 := by
  have hqn : E.tOfAngle (-(1/4)) = 1 := by rw [E.tOfAngle_neg]; exact hq
  have h4 : E.tOfAngle (4⁻¹ : ℚ) = 1 := by simpa using hq
  have h4n : E.tOfAngle (-4⁻¹ : ℚ) = 1 := by simpa using hqn
  have h2 : E.tOfAngle (2⁻¹ : ℚ) = 0 := by simpa using hs
  simp [contractMeasured, anglesAnd, h4, h4n, h2]
  norm_num

end Measured


/-! ## The measured form is the Toffoli (channel semantics)

The exact construction of the measured four-T form on every record branch, and the negative
control that the `condOnLast` correction is necessary. -/

section MeasuredChannel

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X

/-- **The exact construction of the measured four-T dirty-target Toffoli.** On a helper known to
be `|0⟩`, the measured form's channel sends the one-leaf branch at `|b⟩` to exactly two leaves,
with records `[false]` and `[true]`, each of weight `1` and state `2^{-1/2} · |Toffoli(b)⟩`: the
measurement outcome is unbiased, the `condOnLast` correction removes the outcome-dependent sign,
and the helper is returned to `|0⟩`. -/
def measuredConstructionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (r : ExtReg) (c₁ c₂ t h : ℕ),
    c₁ ≠ c₂ → c₁ ≠ t → c₂ ≠ t → c₁ ≠ h → c₂ ≠ h → h ≠ t →
    ∀ b : qs.Basis, RegEncoding.bit h b = false →
      evalChX (measured r c₁ c₂ t h) [⟨1, [], qs.ket b⟩]
        = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩,
           ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩]

/-- The measured form with the `condOnLast` correction DROPPED: AND compute, copy, measure-reset. -/
def measuredNoFix (r : ExtReg) (c₁ c₂ t h : ℕ) : MLowGateX :=
  .seq (.unitary (LowGate.zeroExtend r 1))
    (.seq (.unitary (andCompute c₁ c₂ h))
      (.seq (.unitary (gseq (copyGates t h)))
        (.seq (.measureReset h) (.unitary (LowGate.zeroDealloc r 1)))))

/-- **The correction is necessary** (the negative control): for distinct wires, a helper at `|0⟩`
and both controls set, dropping the `condOnLast` correction leaves the `[true]` branch with the
wrong sign, so the form without it is not the Toffoli. -/
def measuredNeedsCorrectionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (r : ExtReg) (c₁ c₂ t h : ℕ),
    c₁ ≠ c₂ → c₁ ≠ t → c₂ ≠ t → c₁ ≠ h → c₂ ≠ h → h ≠ t →
    ∀ b : qs.Basis, RegEncoding.bit c₁ b = true → RegEncoding.bit c₂ b = true →
      RegEncoding.bit h b = false →
      evalChX (measuredNoFix r c₁ c₂ t h) [⟨1, [], qs.ket b⟩]
        ≠ [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩,
           ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩]

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- The state before the measurement: the helper is in the `|±⟩` basis, with sign given by the AND. -/
theorem sf_pre_measurement (r : ExtReg) {c₁ c₂ t h : ℕ}
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h) (hth : t ≠ h)
    {b : qs.Basis} (hh : RegEncoding.bit h b = false) :
    LowerGateClass.evalL (gseq (copyGates t h))
        (LowerGateClass.evalL (andCompute c₁ c₂ h)
          (LowerGateClass.evalL (LowGate.zeroExtend r 1) (qs.ket b)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset h false (toffoliBasis c₁ c₂ t b))
            + (if (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) then (-1 : ℂ) else 1)
                • qs.ket (wset h true (toffoliBasis c₁ c₂ t b))) := by
  rw [LowerGateClass.evalL_zeroExtend_id, evalL_andCompute_ket h12 h1h h2h hh]
  simp only [copyGates, evalL_gseq_cons, evalL_gseq_nil, LowerGateClass.evalL_CNOT_ket]
  have hbh : RegEncoding.bit h (wset h (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) b)
      = (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) := bit_wset_self _ _ _
  have hbt : RegEncoding.bit t (wset h (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) b)
      = RegEncoding.bit t b := bit_wset_ne hth _ _
  rw [cnotBasis_eq_wset hth.symm, hbh, hbt, wset_comm hth, evalL_H_wset,
    bit_wset_self, wset_wset, wset_wset, toffoliBasis_eq_wset h12 h1t h2t]

/-- Leaf algebra of the measure-and-reset step on a helper superposition. -/
theorem sf_measure_reset_leaves [MeasureClass qs] (h : ℕ) (c : qs.Basis) (u₀ u₁ : ℂ) :
    measureResetBranchL h false
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (u₀ • qs.ket (wset h false c) + u₁ • qs.ket (wset h true c)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) • u₀ • qs.ket (wset h false c) ∧
    measureResetBranchL h true
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (u₀ • qs.ket (wset h false c) + u₁ • qs.ket (wset h true c)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) • u₁ • qs.ket (wset h false c) := by
  have hX : LowerGateClass.evalL (LowGate.X h) (qs.ket (wset h true c)) = qs.ket (wset h false c) := by
    rw [LowerGateClass.evalL_X_ket, bit_wset_self]
    have := wset_wset (qs := qs) h false true c
    simp only [wset] at this ⊢
    simp only [if_true, Bool.false_eq_true, if_false] at this ⊢
    rw [this]
  constructor
  · simp only [Shor.Readout.measureResetBranchL_smul, Shor.Readout.measureResetBranchL_add]
    simp [Shor.measureResetBranchL, Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
  · simp only [Shor.Readout.measureResetBranchL_smul, Shor.Readout.measureResetBranchL_add]
    simp [Shor.measureResetBranchL, Shor.Readout.measProj_qubitReg_ket, bit_wset_self, hX]

/-- The controlled-Z gate acts on a basis ket by the sign of the two control bits. -/
theorem sf_czGate_ket {c₁ c₂ : ℕ} (h12 : c₁ ≠ c₂) (y : qs.Basis) :
    LowerGateClass.evalL (czGate c₁ c₂) (qs.ket y)
      = (if (RegEncoding.bit c₁ y && RegEncoding.bit c₂ y) then (-1 : ℂ) else 1) • qs.ket y := by
  have hA : ∀ v : Bool, RegEncoding.bit c₁ (wset c₂ v y) = RegEncoding.bit c₁ y :=
    fun v => bit_wset_ne h12 v y
  have key : ∀ (z₀ z₁ : ℂ),
      LowerGateClass.evalL (LowGate.CNOT c₁ c₂)
          (((1 / Real.sqrt (2 : ℝ) : ℂ)) • (z₀ • qs.ket (wset c₂ false y)
            + z₁ • qs.ket (wset c₂ true y))) = 
        ((1 / Real.sqrt (2 : ℝ) : ℂ)) • (if RegEncoding.bit c₁ y then
          (z₁ • qs.ket (wset c₂ false y) + z₀ • qs.ket (wset c₂ true y))
          else (z₀ • qs.ket (wset c₂ false y) + z₁ • qs.ket (wset c₂ true y))) := by
    intro z₀ z₁
    simp only [LowerGateClass.evalL_smul, LowerGateClass.evalL_add, LowerGateClass.evalL_CNOT_ket,
      cnotBasis_eq_wset h12, hA, bit_wset_self, wset_wset]
    cases RegEncoding.bit c₁ y <;> simp [add_comm]
  unfold czGate
  simp only [evalL_gseq_cons, evalL_gseq_nil]
  rw [evalL_H_wset]
  rw [← one_smul ℂ (qs.ket (wset c₂ false y)), key]
  cases hA' : RegEncoding.bit c₁ y <;> cases hB : RegEncoding.bit c₂ y <;>
    simp only [ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      Bool.and_false] <;>
    rw [evalL_H_two] <;>
    simp [wset_eq_self hB] <;> norm_num

theorem measured_construction : measuredConstructionStmt := by
  intro qs _ _ _ r c₁ c₂ t h h12 h1t h2t h1h h2h hht b hb
  have hc : toffoliBasis c₁ c₂ t b = wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) (RegEncoding.bit t b)) b :=
    toffoliBasis_eq_wset h12 h1t h2t b
  have hbh : RegEncoding.bit h (toffoliBasis c₁ c₂ t b) = false := by
    rw [hc, bit_wset_ne hht, hb]
  have hb1 : RegEncoding.bit c₁ (toffoliBasis c₁ c₂ t b) = RegEncoding.bit c₁ b := by
    rw [hc, bit_wset_ne h1t]
  have hb2 : RegEncoding.bit c₂ (toffoliBasis c₁ c₂ t b) = RegEncoding.bit c₂ b := by
    rw [hc, bit_wset_ne h2t]
  have hpre := sf_pre_measurement (qs := qs) r h12 h1t h2t h1h h2h hht.symm hb
  have hw := wset_eq_self hbh
  have hcz := sf_czGate_ket (qs := qs) h12 (toffoliBasis c₁ c₂ t b)
  rw [hb1, hb2] at hcz
  have hz : ∀ n ψ, LowerGateClass.evalL (LowGate.zeroDealloc r n) ψ = ψ :=
    fun n ψ => LowerGateClass.evalL_zeroDealloc_id r n ψ
  have hm := sf_measure_reset_leaves (qs := qs) h (toffoliBasis c₁ c₂ t b) 1
    (if (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) then (-1 : ℂ) else 1)
  simp only [one_smul] at hm
  simp only [measured, evalChX, evalChX_condOnLast, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, hpre, hz, hm.1, hm.2,
    List.getLastD_cons, List.getLastD_nil]
  have hm1 := hm.1
  have hm2 := hm.2
  rw [hw] at hm1 hm2
  simp only [hm1, hm2, LowerGateClass.evalL_smul, hcz, smul_smul]
  rw [hw, hcz]
  cases RegEncoding.bit c₁ b && RegEncoding.bit c₂ b <;> simp [smul_smul]

theorem measured_needs_correction : measuredNeedsCorrectionStmt := by
  intro qs _ _ _ r c₁ c₂ t h h12 h1t h2t h1h h2h hht b hb1 hb2 hb
  intro heq
  have hpre := sf_pre_measurement (qs := qs) r h12 h1t h2t h1h h2h hht.symm hb
  rw [hb1, hb2] at hpre
  simp only [Bool.and_self, ite_true] at hpre
  have hL := sf_measure_reset_leaves (qs := qs) h (toffoliBasis c₁ c₂ t b) 1 (-1)
  rw [← one_smul ℂ (qs.ket (wset h false (toffoliBasis c₁ c₂ t b)))] at hpre
  simp only [measuredNoFix, evalChX] at heq
  simp only [List.map, List.flatMap, List.append_nil, List.nil_append, hpre, hL.1, hL.2,
    LowerGateClass.evalL_zeroDealloc_id] at heq
  obtain ⟨h1, h2⟩ := List.cons.inj heq
  obtain ⟨h3, -⟩ := List.cons.inj (List.cons.inj heq).2
  have e1 := congrArg Leaf.st h1
  have e2 := congrArg Leaf.st h3
  simp only at e1 e2
  rw [← e1] at e2
  have hk := Shor.QSemantics.ket_ne_zero qs (wset h false (toffoliBasis c₁ c₂ t b))
  have hs : ((1 / Real.sqrt (2 : ℝ) : ℂ)) ≠ 0 := by
    have : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    simp
  have h4 : ((2 : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) •
      qs.ket (wset h false (toffoliBasis c₁ c₂ t b)) = 0 := by
    simp only [one_smul, neg_smul] at e2
    rw [smul_neg, neg_eq_iff_add_eq_zero] at e2
    rw [mul_comm, mul_smul, two_smul, smul_add]
    exact e2
  rcases smul_eq_zero.1 h4 with h | h
  · exact mul_ne_zero two_ne_zero hs h
  · exact hk h

end MeasuredChannel

end ForShor.Lowering.Construct.DirtyToffoli
