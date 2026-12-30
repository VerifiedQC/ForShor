import ForShor.Lowering.Tree

/-!
# Dirty-target Toffoli variants: the two circuits, and their exact costs

`LowGate.Toffoli` is a primitive of the target language, so a submission that
declares a Toffoli variant is declaring which circuit the primitive is built
from. Two are offered, and neither is a convention: each is a gate list here,
and each is priced by the circuit it actually builds.

* **`toffoliAncillaFree7T`** — the seven-T decomposition over
  `H`, `CNOT` and `Phase` (Nielsen–Chuang; see also arXiv:0803.2316 for the
  T-count lower bound that makes seven the ancilla-free cost). No helper qubit,
  so `ΔQ = 0`; seven rotations of angle `±1/4` (i.e. `T` and `T†`), so seven T;
  no Toffoli of its own.
* **`andCompute4T`** — the four-T compute of the AND of the two controls into a
  clean helper qubit (Gidney, arXiv:1709.06648). Four rotations of angle `±1/4`
  plus one Clifford `S†`, so four T, and one clean helper live while it runs.
  With the helper copied onto the target (`toffoliCleanHelper4TCompute`) this is
  a Toffoli whose helper is still set; the helper is released by Gidney's
  measurement-based uncompute, which costs no T.

**The uncompute is not expressible in the measured language yet.** It is an
X-basis measurement of the helper followed by a `CZ` on the two controls
conditioned on the outcome. `MLowGate.measureReset` is a Z-basis measurement,
and `MLowGate.ffPhase q j` is a single-qubit phase whose angle is the
semiclassical readout's `ffAngle` of the whole record, so neither the basis
change nor a record-controlled two-qubit phase can be written down. Hence this
file proves the node lemma for the ancilla-free variant in full, and for the
clean-helper variant up to the uncompute
(`node_sound_toffoli_clean_helper_4t_compute`); the full clean-helper node waits
on those two language constructors.

**What a node lemma proves here.** `Honours` is the cost-and-interface half:
the declared cost is exactly the cost of the declared circuit, and the walk's
facts hold of it. That the circuits really are `CCX` and the AND is a separate,
semantic claim; it is stated below as a `Prop` with no `sorry` and no axiom
(`ancillaFree7TSoundStmt`, `andCompute4TSoundStmt`) and proved elsewhere. Both
statements were checked numerically on the full 8-dimensional space before being
written down.

Every statement here is per-wire, so it holds at every width.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## Reusable: an exact, measurement-free construction honours its contract

The two circuits are built from `id`, `seq` and the primitives `H`, `X`,
`Phase`, `CNOT` and `Toffoli`. Such a gate charges no clean ancilla and neither
extends nor releases a register, so the library's forward walk is the union of
the entry live set and the wires the gate names, and the peak is that union's
size. The three walk lemmas are proved here rather than imported, so the file
stands on the lowering tree alone.
-/

/-- The gates built from `id`, `seq` and the ancilla-free primitives. -/
def simplePrim : LowGate → Bool
  | .id => true
  | .seq U V => simplePrim U && simplePrim V
  | .H _ => true
  | .X _ => true
  | .Phase _ _ => true
  | .CNOT _ _ => true
  | .Toffoli _ _ _ => true
  | _ => false

/-- Such a gate charges no clean scratch. -/
theorem scratchFor_simplePrim (m : NegationMethod) :
    ∀ (g : LowGate), simplePrim g = true → QubitCount.scratchFor m g = 0
  | .id, _ => rfl
  | .seq U V, h => by
      simp only [simplePrim, Bool.and_eq_true] at h
      show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) U)
        (LowGate.resources (shorGateResourceModelFor m) V)).cleanAnc = 0
      have hU : (LowGate.resources (shorGateResourceModelFor m) U).cleanAnc = 0 :=
        scratchFor_simplePrim m U h.1
      have hV : (LowGate.resources (shorGateResourceModelFor m) V).cleanAnc = 0 :=
        scratchFor_simplePrim m V h.2
      simp [GateResources.seq, hU, hV]
  | .H _, _ => rfl
  | .X _, _ => rfl
  | .Phase _ _, _ => rfl
  | .CNOT _ _, _ => rfl
  | .Toffoli _ _ _, _ => rfl
  | .adj _, h => by simp [simplePrim] at h
  | .RadixReverse _ _, h => by simp [simplePrim] at h
  | .ShiftL _ _, h => by simp [simplePrim] at h
  | .ShiftR _ _, h => by simp [simplePrim] at h
  | .Negate _, h => by simp [simplePrim] at h
  | .AddScaled _ _ _ _, h => by simp [simplePrim] at h
  | .zeroExtend _ _, h => by simp [simplePrim] at h
  | .signExtend _ _, h => by simp [simplePrim] at h
  | .zeroDealloc _ _, h => by simp [simplePrim] at h
  | .signDealloc _ _, h => by simp [simplePrim] at h

/-- The forward walk of such a gate is the union of the live set and its wires. -/
theorem after_simplePrim : ∀ (g : LowGate), simplePrim g = true → ∀ (L : Finset ℕ),
    QubitCount.after g true L = L ∪ LowGate.usedQubits g
  | .id, _, L => by simp [QubitCount.after, LowGate.usedQubits]
  | .seq U V, h, L => by
      simp only [simplePrim, Bool.and_eq_true] at h
      show QubitCount.after V true (QubitCount.after U true L) = _
      rw [after_simplePrim U h.1 L, after_simplePrim V h.2 _]
      simp only [LowGate.usedQubits, Finset.union_assoc]
  | .H _, _, _ => rfl
  | .X _, _, _ => rfl
  | .Phase _ _, _, _ => rfl
  | .CNOT _ _, _, _ => rfl
  | .Toffoli _ _ _, _, _ => rfl
  | .adj _, h, _ => by simp [simplePrim] at h
  | .RadixReverse _ _, h, _ => by simp [simplePrim] at h
  | .ShiftL _ _, h, _ => by simp [simplePrim] at h
  | .ShiftR _ _, h, _ => by simp [simplePrim] at h
  | .Negate _, h, _ => by simp [simplePrim] at h
  | .AddScaled _ _ _ _, h, _ => by simp [simplePrim] at h
  | .zeroExtend _ _, h, _ => by simp [simplePrim] at h
  | .signExtend _ _, h, _ => by simp [simplePrim] at h
  | .zeroDealloc _ _, h, _ => by simp [simplePrim] at h
  | .signDealloc _ _, h, _ => by simp [simplePrim] at h

/-- The peak of such a gate is the size of that union. -/
theorem peak_simplePrim (m : NegationMethod) :
    ∀ (g : LowGate), simplePrim g = true → ∀ (L : Finset ℕ),
      QubitCount.peak (QubitCount.scratchFor m) g true L = (L ∪ LowGate.usedQubits g).card
  | .id, _, L => by simp [QubitCount.peak, LowGate.usedQubits]
  | .seq U V, h, L => by
      simp only [simplePrim, Bool.and_eq_true] at h
      show max (QubitCount.peak (QubitCount.scratchFor m) U true L)
        (QubitCount.peak (QubitCount.scratchFor m) V true (QubitCount.after U true L)) = _
      rw [peak_simplePrim m U h.1 L, after_simplePrim U h.1 L, peak_simplePrim m V h.2 _]
      have e : (L ∪ LowGate.usedQubits U) ∪ LowGate.usedQubits V
          = L ∪ LowGate.usedQubits (LowGate.seq U V) := by
        simp only [LowGate.usedQubits, Finset.union_assoc]
      rw [e]
      exact max_eq_right (Finset.card_le_card (by
        intro x hx
        simp only [LowGate.usedQubits, Finset.mem_union] at hx ⊢
        tauto))
  | .H q, _, L => by
      show (L ∪ LowGate.usedQubits (LowGate.H q)).card + QubitCount.scratchFor m (.H q) = _
      rw [scratchFor_simplePrim m _ rfl, Nat.add_zero]
  | .X q, _, L => by
      show (L ∪ LowGate.usedQubits (LowGate.X q)).card + QubitCount.scratchFor m (.X q) = _
      rw [scratchFor_simplePrim m _ rfl, Nat.add_zero]
  | .Phase q a, _, L => by
      show (L ∪ LowGate.usedQubits (LowGate.Phase q a)).card
        + QubitCount.scratchFor m (.Phase q a) = _
      rw [scratchFor_simplePrim m _ rfl, Nat.add_zero]
  | .CNOT c t, _, L => by
      show (L ∪ LowGate.usedQubits (LowGate.CNOT c t)).card
        + QubitCount.scratchFor m (.CNOT c t) = _
      rw [scratchFor_simplePrim m _ rfl, Nat.add_zero]
  | .Toffoli c₁ c₂ t, _, L => by
      show (L ∪ LowGate.usedQubits (LowGate.Toffoli c₁ c₂ t)).card
        + QubitCount.scratchFor m (.Toffoli c₁ c₂ t) = _
      rw [scratchFor_simplePrim m _ rfl, Nat.add_zero]
  | .adj _, h, _ => by simp [simplePrim] at h
  | .RadixReverse _ _, h, _ => by simp [simplePrim] at h
  | .ShiftL _ _, h, _ => by simp [simplePrim] at h
  | .ShiftR _ _, h, _ => by simp [simplePrim] at h
  | .Negate _, h, _ => by simp [simplePrim] at h
  | .AddScaled _ _ _ _, h, _ => by simp [simplePrim] at h
  | .zeroExtend _ _, h, _ => by simp [simplePrim] at h
  | .signExtend _ _, h, _ => by simp [simplePrim] at h
  | .zeroDealloc _ _, h, _ => by simp [simplePrim] at h
  | .signDealloc _ _, h, _ => by simp [simplePrim] at h

/-- Such a gate, all of whose wires are live, is well formed. -/
theorem wellFormed_simplePrim : ∀ (g : LowGate), simplePrim g = true → ∀ (L : Finset ℕ),
    LowGate.usedQubits g ⊆ L → QubitCount.WellFormed g true L
  | .id, _, _, _ => trivial
  | .seq U V, h, L, hs => by
      simp only [simplePrim, Bool.and_eq_true] at h
      simp only [LowGate.usedQubits, Finset.union_subset_iff] at hs
      refine ⟨wellFormed_simplePrim U h.1 L hs.1, ?_⟩
      rw [after_simplePrim U h.1 L]
      exact wellFormed_simplePrim V h.2 _ (hs.2.trans Finset.subset_union_left)
  | .H _, _, _, hs => hs
  | .X _, _, _, hs => hs
  | .Phase _ _, _, _, hs => hs
  | .CNOT _ _, _, _, hs => hs
  | .Toffoli _ _ _, _, _, hs => hs
  | .adj _, h, _, _ => by simp [simplePrim] at h
  | .RadixReverse _ _, h, _, _ => by simp [simplePrim] at h
  | .ShiftL _ _, h, _, _ => by simp [simplePrim] at h
  | .ShiftR _ _, h, _, _ => by simp [simplePrim] at h
  | .Negate _, h, _, _ => by simp [simplePrim] at h
  | .AddScaled _ _ _ _, h, _, _ => by simp [simplePrim] at h
  | .zeroExtend _ _, h, _, _ => by simp [simplePrim] at h
  | .signExtend _ _, h, _, _ => by simp [simplePrim] at h
  | .zeroDealloc _ _, h, _, _ => by simp [simplePrim] at h
  | .signDealloc _ _, h, _, _ => by simp [simplePrim] at h

/-- The contract of an exact, coherent construction entered with live set `L`:
every cost field is the library's own walk, and the error ledger is empty. -/
def exactNodeContract (E : CostEnv) (g : LowGate) (L : Finset ℕ) : CoreContract where
  den := .unitary g
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary g) L'
  toffoli := toffoliCount E.negation (.unitary g)
  rotations := rotationAnglesM (.unitary g)
  tExact := E.tOfToffoli * (toffoliCount E.negation (.unitary g) : ℚ)
    + ((rotationAnglesM (.unitary g)).map E.tOfAngle).sum
  err := []

/-- **The validator of any exact primitive-only construction on live wires.** -/
theorem honours_exactNodeContract (E : CostEnv) (g : LowGate) (L : Finset ℕ)
    (hprim : simplePrim g = true) (hs : LowGate.usedQubits g ⊆ L)
    (herr : E.errSound [] (.unitary g)) :
    Honours E (exactNodeContract E g L) := by
  have hafter : MLowGate.after (.unitary g) L = L := by
    show QubitCount.after g true L = L
    rw [after_simplePrim g hprim L]
    exact Finset.union_eq_left.mpr hs
  exact
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := rfl
          texact_eq := rfl
          err_sound := herr }
      peak_def := fun _ => rfl
      live_out := hafter
      coherent_spec := fun _ => rfl
      adjointable_spec := fun _ => ⟨rfl, rfl⟩
      clean_spec := fun _ => rfl
      wf_den := wellFormed_simplePrim g hprim L hs }

/-! ## The two circuits -/

/-- **The ancilla-free seven-T dirty-target Toffoli** on controls `a`, `b` and
target `t`: the standard `H`/`CNOT`/`T` decomposition of `CCX`, with no helper
qubit and no assumption about the target's state. -/
def toffoliAncillaFree7T (a b t : ℕ) : LowGate :=
  LowGate.H t ;; LowGate.CNOT b t ;; LowGate.Phase t (-(1 / 4)) ;;
  LowGate.CNOT a t ;; LowGate.Phase t (1 / 4) ;;
  LowGate.CNOT b t ;; LowGate.Phase t (-(1 / 4)) ;;
  LowGate.CNOT a t ;; LowGate.Phase t (1 / 4) ;;
  LowGate.Phase b (1 / 4) ;; LowGate.H t ;;
  LowGate.CNOT a b ;; LowGate.Phase b (-(1 / 4)) ;;
  LowGate.Phase a (1 / 4) ;; LowGate.CNOT a b

/-- **Gidney's four-T AND compute** of the controls `a`, `b` into the clean
helper `h` (arXiv:1709.06648): four `T`/`T†` and one Clifford `S†`. -/
def andCompute4T (a b h : ℕ) : LowGate :=
  LowGate.H h ;; LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4)) ;;
  LowGate.CNOT a h ;; LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4)) ;;
  LowGate.H h ;; LowGate.Phase h (-(1 / 2))

/-- **The clean-helper four-T dirty-target Toffoli, up to the uncompute**: the
AND of the controls into the clean helper, copied onto the dirty target. The
helper is released by the measurement-based uncompute, which costs no T and
which the measured language cannot yet express (see the module docstring). -/
def toffoliCleanHelper4TCompute (a b h t : ℕ) : LowGate :=
  andCompute4T a b h ;; LowGate.CNOT h t

/-! ## Shape and support -/

@[simp] theorem simplePrim_ancillaFree7T (a b t : ℕ) :
    simplePrim (toffoliAncillaFree7T a b t) = true := rfl

@[simp] theorem simplePrim_andCompute4T (a b h : ℕ) : simplePrim (andCompute4T a b h) = true := rfl

@[simp] theorem simplePrim_cleanHelper4TCompute (a b h t : ℕ) :
    simplePrim (toffoliCleanHelper4TCompute a b h t) = true := rfl

theorem usedQubits_ancillaFree7T_subset (a b t : ℕ) (L : Finset ℕ)
    (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) :
    LowGate.usedQubits (toffoliAncillaFree7T a b t) ⊆ L := by
  intro x hx
  have hx' : x = a ∨ x = b ∨ x = t := by
    simp only [toffoliAncillaFree7T, LowGate.usedQubits, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx
    tauto
  rcases hx' with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact ht

theorem usedQubits_cleanHelper4TCompute_subset (a b h t : ℕ) (L : Finset ℕ)
    (ha : a ∈ L) (hb : b ∈ L) (hh : h ∈ L) (ht : t ∈ L) :
    LowGate.usedQubits (toffoliCleanHelper4TCompute a b h t) ⊆ L := by
  intro x hx
  have hx' : x = a ∨ x = b ∨ x = h ∨ x = t := by
    simp only [toffoliCleanHelper4TCompute, andCompute4T, LowGate.usedQubits, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  rcases hx' with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hh
  · exact ht

/-! ## Exact costs

Neither circuit contains a `LowGate.Toffoli`: they ARE the decomposition, so the
`toffoli` field is zero and the whole price is the rotations'.
-/

@[simp] theorem toffoli_ancillaFree7T (m : NegationMethod) (a b t : ℕ) :
    toffoliCount m (.unitary (toffoliAncillaFree7T a b t)) = 0 := rfl

@[simp] theorem toffoli_cleanHelper4TCompute (m : NegationMethod) (a b h t : ℕ) :
    toffoliCount m (.unitary (toffoliCleanHelper4TCompute a b h t)) = 0 := rfl

/-- The ancilla-free variant charges exactly seven rotations. -/
theorem card_rotations_ancillaFree7T (a b t : ℕ) :
    Multiset.card (rotationAnglesM (.unitary (toffoliAncillaFree7T a b t))) = 7 := by
  simp [toffoliAncillaFree7T, rotationAnglesM, rotationAngles]

/-- The clean-helper compute charges five rotations: four `T`-angles and one
Clifford `S†`. -/
theorem card_rotations_cleanHelper4TCompute (a b h t : ℕ) :
    Multiset.card (rotationAnglesM (.unitary (toffoliCleanHelper4TCompute a b h t))) = 5 := by
  simp [toffoliCleanHelper4TCompute, andCompute4T, rotationAnglesM, rotationAngles]

/-- **Seven T.** In an environment that prices a `T`-angle at one T, the exact T
of the ancilla-free variant is seven. -/
theorem tExact_ancillaFree7T (E : CostEnv) (a b t : ℕ) (hT : E.tOfAngle (1 / 4) = 1) :
    E.tOfToffoli * (toffoliCount E.negation (.unitary (toffoliAncillaFree7T a b t)) : ℚ)
        + ((rotationAnglesM (.unitary (toffoliAncillaFree7T a b t))).map E.tOfAngle).sum = 7 := by
  rw [toffoli_ancillaFree7T]
  simp only [Nat.cast_zero, mul_zero, zero_add, toffoliAncillaFree7T,
    rotationAnglesM, rotationAngles]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_zero, Multiset.sum_zero, E.tOfAngle_neg, hT]
  norm_num

/-- **Four T.** In an environment that prices a `T`-angle at one T and a Clifford
angle at zero, the exact T of the clean-helper compute is four. -/
theorem tExact_cleanHelper4TCompute (E : CostEnv) (a b h t : ℕ) (hT : E.tOfAngle (1 / 4) = 1)
    (hS : E.tOfAngle (1 / 2) = 0) :
    E.tOfToffoli * (toffoliCount E.negation (.unitary (toffoliCleanHelper4TCompute a b h t)) : ℚ)
        + ((rotationAnglesM (.unitary (toffoliCleanHelper4TCompute a b h t))).map
            E.tOfAngle).sum = 4 := by
  rw [toffoli_cleanHelper4TCompute]
  simp only [Nat.cast_zero, mul_zero, zero_add,
    toffoliCleanHelper4TCompute, andCompute4T, rotationAnglesM, rotationAngles]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_zero, Multiset.sum_zero, E.tOfAngle_neg, hT, hS]
  norm_num

/-- **`ΔQ = 0`.** The ancilla-free variant borrows nothing: from a live set
holding its three wires it peaks at that live set. -/
theorem peak_ancillaFree7T (m : NegationMethod) (a b t : ℕ) (L : Finset ℕ)
    (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) :
    MLowGate.peakQubitsFor m (.unitary (toffoliAncillaFree7T a b t)) L = L.card := by
  show QubitCount.peak (QubitCount.scratchFor m) (toffoliAncillaFree7T a b t) true L = L.card
  rw [peak_simplePrim m _ (simplePrim_ancillaFree7T a b t) L,
    Finset.union_eq_left.mpr (usedQubits_ancillaFree7T_subset a b t L ha hb ht)]

/-- **`ΔQ = +1`.** The clean-helper variant has exactly one helper qubit live
while it runs, beside the three data wires. -/
theorem peak_cleanHelper4TCompute (m : NegationMethod) (a b h t : ℕ) (L : Finset ℕ)
    (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) (hh : h ∉ L) :
    MLowGate.peakQubitsFor m (.unitary (toffoliCleanHelper4TCompute a b h t)) (insert h L)
      = L.card + 1 := by
  show QubitCount.peak (QubitCount.scratchFor m) (toffoliCleanHelper4TCompute a b h t) true
    (insert h L) = L.card + 1
  rw [peak_simplePrim m _ (simplePrim_cleanHelper4TCompute a b h t) (insert h L),
    Finset.union_eq_left.mpr (usedQubits_cleanHelper4TCompute_subset a b h t (insert h L)
      (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      (Finset.mem_insert_self h L) (Finset.mem_insert_of_mem ht)),
    Finset.card_insert_of_notMem hh]

/-! ## The nodes -/

/-- The wires of a dirty-target Toffoli at each width: two controls, a target
and (for the clean-helper variant) one helper. -/
structure TofWires where
  /-- first control -/
  a : ℕ → ℕ
  /-- second control -/
  b : ℕ → ℕ
  /-- dirty target -/
  t : ℕ → ℕ
  /-- clean helper, used by the clean-helper variant only -/
  h : ℕ → ℕ

/-- Admissibility of the ancilla-free node: the three wires are live. -/
def tofWf (W : TofWires) (_p : Params) (ctx : Ctx) : Prop :=
  W.a ctx.n ∈ ctx.live ∧ W.b ctx.n ∈ ctx.live ∧ W.t ctx.n ∈ ctx.live

/-- Admissibility of the clean-helper node: the three wires and the helper are
live (the helper is borrowed clean from the pool, so it is live while the node
runs). -/
def tofHelperWf (W : TofWires) (_p : Params) (ctx : Ctx) : Prop :=
  W.a ctx.n ∈ ctx.live ∧ W.b ctx.n ∈ ctx.live ∧ W.t ctx.n ∈ ctx.live ∧ W.h ctx.n ∈ ctx.live

/-- The ancilla-free node. No controlled form is offered: a controlled
dirty-target Toffoli is a different circuit with its own exact cost, so it is
its own provider, not a derived one. -/
def ancillaFree7TContract (E : CostEnv) (W : TofWires) (_p : Params) (ctx : Ctx) : NodeContract :=
  { exactNodeContract E (toffoliAncillaFree7T (W.a ctx.n) (W.b ctx.n) (W.t ctx.n)) ctx.live with
    ctrl? := none }

/-- The clean-helper node, up to the uncompute. -/
def cleanHelper4TComputeContract (E : CostEnv) (W : TofWires) (_p : Params) (ctx : Ctx) :
    NodeContract :=
  { exactNodeContract E
      (toffoliCleanHelper4TCompute (W.a ctx.n) (W.b ctx.n) (W.h ctx.n) (W.t ctx.n)) ctx.live with
    ctrl? := none }

/-- **`node_sound_toffoli_ancilla_free_7t`.** -/
theorem node_sound_toffoli_ancilla_free_7t (E : CostEnv) (W : TofWires)
    (herr : ∀ a b t : ℕ, E.errSound [] (.unitary (toffoliAncillaFree7T a b t))) :
    NodeSoundStatement E (tofWf W) (ancillaFree7TContract E W) := by
  rintro p ctx ⟨ha, hb, ht⟩
  exact honours_exactNodeContract E
    (toffoliAncillaFree7T (W.a ctx.n) (W.b ctx.n) (W.t ctx.n)) ctx.live
    (simplePrim_ancillaFree7T (W.a ctx.n) (W.b ctx.n) (W.t ctx.n))
    (usedQubits_ancillaFree7T_subset (W.a ctx.n) (W.b ctx.n) (W.t ctx.n) ctx.live ha hb ht)
    (herr (W.a ctx.n) (W.b ctx.n) (W.t ctx.n))

/-- No controlled form is offered, so the `conn_ctrl` obligation is met
vacuously. -/
theorem node_ctrl_toffoli_ancilla_free_7t (E : CostEnv) (W : TofWires) :
    NodeCtrlSpecStatement E (tofWf W) (ancillaFree7TContract E W) := by
  rintro p ctx _ cc hcc
  exact absurd hcc (by simp [ancillaFree7TContract])

/-- **`node_sound_toffoli_clean_helper_4t_compute`**: the clean-helper variant
up to its measurement-based uncompute. -/
theorem node_sound_toffoli_clean_helper_4t_compute (E : CostEnv) (W : TofWires)
    (herr : ∀ a b h t : ℕ, E.errSound [] (.unitary (toffoliCleanHelper4TCompute a b h t))) :
    NodeSoundStatement E (tofHelperWf W) (cleanHelper4TComputeContract E W) := by
  rintro p ctx ⟨ha, hb, ht, hh⟩
  exact honours_exactNodeContract E
    (toffoliCleanHelper4TCompute (W.a ctx.n) (W.b ctx.n) (W.h ctx.n) (W.t ctx.n)) ctx.live
    (simplePrim_cleanHelper4TCompute (W.a ctx.n) (W.b ctx.n) (W.h ctx.n) (W.t ctx.n))
    (usedQubits_cleanHelper4TCompute_subset (W.a ctx.n) (W.b ctx.n) (W.h ctx.n) (W.t ctx.n)
      ctx.live ha hb hh ht)
    (herr (W.a ctx.n) (W.b ctx.n) (W.h ctx.n) (W.t ctx.n))

theorem node_ctrl_toffoli_clean_helper_4t_compute (E : CostEnv) (W : TofWires) :
    NodeCtrlSpecStatement E (tofHelperWf W) (cleanHelper4TComputeContract E W) := by
  rintro p ctx _ cc hcc
  exact absurd hcc (by simp [cleanHelper4TComputeContract])

/-! ## The semantic claims (statement layer)

Definitions only: no `sorry`, no axiom. Both were checked numerically on the
whole 8-dimensional space before being written down.
-/

/-- The ancilla-free circuit is exactly `CCX` on the three wires, in every
low-gate semantics. -/
def ancillaFree7TSoundStmt (a b t : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    LowerGateClass.evalL (toffoliAncillaFree7T a b t) (qs.ket bs)
      = qs.ket (toffoliBasis a b t bs)

/-- The AND compute writes the AND of the controls into a helper entered at
`|0⟩`, leaving the controls alone. -/
def andCompute4TSoundStmt (a b h : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    a ≠ b → a ≠ h → b ≠ h → RegEncoding.bit h bs = false →
      LowerGateClass.evalL (andCompute4T a b h) (qs.ket bs)
        = qs.ket (RegEncoding.writeNat (qubitReg h)
            (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0) bs)

/-- The clean-helper compute is `CCX` on the target with the helper left holding
the AND of the controls. Its uncompute, which returns the helper to `|0⟩` at no
T cost, needs an X-basis measurement and a record-controlled `CZ`, neither of
which the measured language has. -/
def cleanHelper4TComputeSoundStmt (a b h t : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    a ≠ b → a ≠ h → b ≠ h → a ≠ t → b ≠ t → h ≠ t → RegEncoding.bit h bs = false →
      LowerGateClass.evalL (toffoliCleanHelper4TCompute a b h t) (qs.ket bs)
        = qs.ket (RegEncoding.writeNat (qubitReg h)
            (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0)
            (toffoliBasis a b t bs))

end ForShor.Lowering.Tree
