import ForShor.ShorVerification.Implementation.QubitCount.Statement
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# The live-qubit peak of a primitive-only gate

A gate built only from `id`, `seq`, `adj` and the primitives `H`, `X`, `Phase`, `CNOT`, `Toffoli` and
`RadixReverse` charges no clean ancilla (`resources`, Framework/Gatecount/ResourceModel.lean: `{h := 1}`, ...,
`radixReverseResources`, all with `cleanAnc = 0`) and neither extends nor releases a register, so ForShor's live-set
walk (`QubitCount.peak`) reaches exactly the union of the starting live set and the qubits the gate names.

Moved here from `hybrid/integration/PeakLemma.lean` (which now re-exports this module) so that the core library's
ancilla-free lowerers (`Implementation/AF`) can use it: their circuits are primitive-only, so their peak is the
operands' own qubits (`need = 0`).
-/

namespace Shor
open QubitCount

/-- The gates built only from `id`, `seq`, `adj` and the primitives with no clean ancilla and no register extension. -/
def LowGate.primOnly : LowGate → Bool
  | .id => true
  | .seq U V => U.primOnly && V.primOnly
  | .adj U => U.primOnly
  | .H _ => true
  | .X _ => true
  | .Phase _ _ => true
  | .CNOT _ _ => true
  | .Toffoli _ _ _ => true
  | .RadixReverse _ _ => true
  | _ => false

namespace QubitCount

theorem after_primOnly : ∀ (g : LowGate), g.primOnly = true → ∀ (d : Bool) (L : Finset ℕ),
    after g d L = L ∪ g.usedQubits
  | .id, _, _, L => by simp [after, LowGate.usedQubits]
  | .seq U V, h, d, L => by
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      cases d
      · simp only [after, LowGate.usedQubits]
        rw [after_primOnly V h.2, after_primOnly U h.1]
        ext x; simp only [Finset.mem_union]; tauto
      · simp only [after, LowGate.usedQubits]
        rw [after_primOnly U h.1, after_primOnly V h.2, Finset.union_assoc]
  | .adj U, h, d, L => by
      simp only [LowGate.primOnly] at h
      simp only [after, LowGate.usedQubits]
      exact after_primOnly U h _ _
  | .H _, _, _, _ => rfl
  | .X _, _, _, _ => rfl
  | .Phase _ _, _, _, _ => rfl
  | .CNOT _ _, _, _, _ => rfl
  | .Toffoli _ _ _, _, _, _ => rfl
  | .RadixReverse _ _, _, _, _ => rfl
  | .ShiftL _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .Negate _, h, _, _ => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h, _, _ => by simp [LowGate.primOnly] at h

/-- **The peak of a primitive-only gate is its live union**, in either walking direction, for any charge function that is
zero on the primitive-only gates. -/
theorem peak_primOnly (anc : LowGate → ℕ) (hanc : ∀ g, g.primOnly = true → anc g = 0) :
    ∀ (g : LowGate), g.primOnly = true → ∀ (d : Bool) (L : Finset ℕ),
      peak anc g d L = (L ∪ g.usedQubits).card
  | .id, _, _, L => by simp [peak, LowGate.usedQubits]
  | .seq U V, h, d, L => by
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      cases d
      · simp only [peak, LowGate.usedQubits]
        rw [peak_primOnly anc hanc V h.2, after_primOnly V h.2, peak_primOnly anc hanc U h.1]
        have e : (L ∪ V.usedQubits) ∪ U.usedQubits = L ∪ (U.usedQubits ∪ V.usedQubits) := by
          ext x; simp only [Finset.mem_union]; tauto
        rw [e]
        exact max_eq_right (Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
      · simp only [peak, LowGate.usedQubits]
        rw [peak_primOnly anc hanc U h.1, after_primOnly U h.1, peak_primOnly anc hanc V h.2,
          Finset.union_assoc]
        exact max_eq_right (Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  | .adj U, h, d, L => by
      simp only [LowGate.primOnly] at h
      simp only [peak, LowGate.usedQubits]
      exact peak_primOnly anc hanc U h _ _
  | .H q, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .X q, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .Phase q a, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .CNOT c t, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .Toffoli a b t, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .RadixReverse r m, h, _, L => by
      simp only [peak]; rw [hanc _ h]; rfl
  | .ShiftL _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .Negate _, h, _, _ => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h, _, _ => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h, _, _ => by simp [LowGate.primOnly] at h

end QubitCount

/-- Every resource model whose `radixReverse` charges no clean ancilla charges none on a primitive-only gate. -/
theorem LowGate.cleanAnc_primOnly (M : LowGateResourceModel)
    (hR : ∀ r m, (M.radixReverse r m).cleanAnc = 0) :
    ∀ (g : LowGate), g.primOnly = true → (LowGate.resources M g).cleanAnc = 0
  | .id, _ => rfl
  | .seq U V, h => by
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.resources, GateResources.seq, LowGate.cleanAnc_primOnly M hR U h.1,
        LowGate.cleanAnc_primOnly M hR V h.2, max_self]
  | .adj U, h => by
      simp only [LowGate.primOnly] at h
      exact LowGate.cleanAnc_primOnly M hR U h
  | .H _, _ => rfl
  | .X _, _ => rfl
  | .Phase _ _, _ => rfl
  | .CNOT _ _, _ => rfl
  | .Toffoli _ _ _, _ => rfl
  | .RadixReverse r m, _ => hR r m
  | .ShiftL _ _, h => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h => by simp [LowGate.primOnly] at h
  | .Negate _, h => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h => by simp [LowGate.primOnly] at h

/-- The Shor resource model under either negation method charges `radixReverse` no clean ancilla. -/
theorem shorModel_radixReverse_cleanAnc (m : NegationMethod) (r : Reg) (n : ℕ) :
    ((shorGateResourceModelFor m).radixReverse r n).cleanAnc = 0 := rfl

theorem scratchFor_primOnly (m : NegationMethod) (g : LowGate) (h : g.primOnly = true) :
    QubitCount.scratchFor m g = 0 :=
  LowGate.cleanAnc_primOnly _ (shorModel_radixReverse_cleanAnc m) g h

theorem scratch_primOnly (g : LowGate) (h : g.primOnly = true) : QubitCount.scratch g = 0 :=
  LowGate.cleanAnc_primOnly _ (fun _r _m => rfl) g h

/-- **ForShor's peak of a primitive-only gate (default `oneQubit` model): the live union.** -/
theorem LowGate.peakQubits_primOnly (g : LowGate) (h : g.primOnly = true) (L : Finset ℕ) :
    g.peakQubits L = (L ∪ g.usedQubits).card :=
  QubitCount.peak_primOnly _ (fun g' h' => scratch_primOnly g' h') g h true L

/-- The same under either negation method. -/
theorem LowGate.peakQubitsFor_primOnly (m : NegationMethod) (g : LowGate) (h : g.primOnly = true)
    (L : Finset ℕ) : g.peakQubitsFor m L = (L ∪ g.usedQubits).card :=
  QubitCount.peak_primOnly _ (fun g' h' => scratchFor_primOnly m g' h') g h true L

/-- A primitive-only gate that names only qubits of `S`, started from `L`, peaks at most at `|L ∪ S|`. -/
theorem LowGate.peakQubits_le_of_support (g : LowGate) (h : g.primOnly = true) (L S : Finset ℕ)
    (hS : g.usedQubits ⊆ S) : g.peakQubits L ≤ (L ∪ S).card := by
  rw [LowGate.peakQubits_primOnly g h]
  exact Finset.card_le_card (Finset.union_subset_union_right hS)

/-- Started from its whole owned allocation `S`, it peaks exactly at the allocation: no qubit beyond `S` is ever live. -/
theorem LowGate.peakQubits_eq_of_support (g : LowGate) (h : g.primOnly = true) (S : Finset ℕ)
    (hS : g.usedQubits ⊆ S) : g.peakQubits S = S.card := by
  rw [LowGate.peakQubits_primOnly g h, Finset.union_eq_left.mpr hS]

theorem LowGate.peakQubitsFor_eq_of_support (m : NegationMethod) (g : LowGate) (h : g.primOnly = true)
    (S : Finset ℕ) (hS : g.usedQubits ⊆ S) : g.peakQubitsFor m S = S.card := by
  rw [LowGate.peakQubitsFor_primOnly m g h, Finset.union_eq_left.mpr hS]

#print axioms QubitCount.after_primOnly
#print axioms QubitCount.peak_primOnly
#print axioms LowGate.cleanAnc_primOnly
#print axioms LowGate.peakQubits_primOnly
#print axioms LowGate.peakQubitsFor_primOnly
#print axioms LowGate.peakQubits_eq_of_support
#print axioms LowGate.peakQubitsFor_eq_of_support

end Shor
