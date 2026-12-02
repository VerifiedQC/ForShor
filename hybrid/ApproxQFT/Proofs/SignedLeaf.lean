import ApproxQFT.SignedLeafBins
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf

namespace ArithmeticAQFT

open Shor PhaseFrequency
open scoped BigOperators

/-- The pinned upstream stopping circuit. A present control selects the controlled leaf. -/
def signedLeafGate (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg) : LowGate :=
  match ctrl with
  | none => LowGate.Naive_SignedPhaseProd φ x z
  | some q => LowGate.Naive_CSignedPhaseProd q φ x z

/-- Only active wires enter the primitive gates. -/
structure SignedLeafWires (ctrl : Option ℕ) (x z : ExtReg) : Prop where
  apart : x.active.qubits.Disjoint z.active.qubits
  outside : ∀ q ∈ ctrl, q ∉ x.active.qubits ∧ q ∉ z.active.qubits

private def pairGate (ctrl : Option ℕ) (q t : ℕ) (θ : Angle) : LowGate :=
  match ctrl with
  | none => LowGate.CPhase q t θ
  | some k => LowGate.CCPhase k q t θ

private def gatesForPairs (c : Bool) (n : ℕ) : GateResources :=
  { cnot := 2*n, toffoli := (if c then 2 else 0)*n, rz := (if c then 5 else 3)*n }

def signedLeafResources (controlled : Bool) (a b : ℕ) : GateResources :=
  gatesForPairs controlled (a*b)

private theorem pair_exact {ctrl : Option ℕ} {x z : ExtReg} (h : SignedLeafWires ctrl x z)
    {xt zt : ℕ × ℤ} (hx : xt ∈ signedTerms x) (hz : zt ∈ signedTerms z)
    (θ : Angle) :
    (∀ M, LowGate.resources M (pairGate ctrl xt.1 zt.1 θ) = gatesForPairs ctrl.isSome 1) ∧
    phaseHistogram (pairGate ctrl xt.1 zt.1 θ) =
      binHistogram (signedPairBins ctrl.isSome θ 1) := by
  have xmem := LowerGateClass.signedTerms_fst_mem hx
  have zmem := LowerGateClass.signedTerms_fst_mem hz
  have hne : xt.1 ≠ zt.1 := fun e => List.disjoint_left.mp h.apart xmem (e ▸ zmem)
  cases ctrl with
  | none =>
    constructor
    · exact fun M => cphase_resources M _ _ hne _
    · simp [pairGate, LowGate.CPhase, hne, phaseHistogram, signedPairBins, neg_div, two_nsmul]
  | some k =>
    obtain ⟨hkx, hkz⟩ := h.outside k (by simp)
    have hk₁ : k ≠ xt.1 := fun e => hkx (e ▸ xmem)
    have hk₂ : k ≠ zt.1 := fun e => hkz (e ▸ zmem)
    constructor
    · intro M
      simp only [pairGate, LowGate.CCPhase, hk₁, hk₂, hne, ite_false,
        LowGate.CPhase, LowGate.resources]
      rfl
    · simp [pairGate, LowGate.CCPhase, LowGate.CPhase, hk₁, hk₂, hne,
        phaseHistogram, signedPairBins, neg_div, two_nsmul, Multiset.cons_swap]

private def gateList (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg) :=
  (signedTerms x).flatMap fun xt => (signedTerms z).map fun zt =>
    pairGate ctrl xt.1 zt.1 (φ * (xt.2 : ℚ) * (zt.2 : ℚ))

private theorem gate_eq (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg) :
    signedLeafGate ctrl φ x z = LowGate.sequence (gateList ctrl φ x z) := by
  cases ctrl <;> rfl

private theorem sequence_resources (gs : List LowGate) (M : LowGateResourceModel) (c : Bool)
    (he : ∀ g ∈ gs, LowGate.resources M g = gatesForPairs c 1) :
    LowGate.resources M (LowGate.sequence gs) = gatesForPairs c gs.length := by
  induction gs with
  | nil => cases c <;> rfl
  | cons g gs ih =>
    have hg := he g List.mem_cons_self
    have hgs := ih (fun u hu => he u (List.mem_cons_of_mem _ hu))
    cases c <;> simp [LowGate.sequence, LowGate.resources, hg, hgs, gatesForPairs,
      GateResources.seq, Nat.mul_succ, Nat.add_comm]

theorem signedLeafResources_eq (M : LowGateResourceModel) (ctrl : Option ℕ) (φ : Angle)
    (x z : ExtReg) (h : SignedLeafWires ctrl x z) :
    signedLeafResources ctrl.isSome x.width z.width =
      LowGate.resources M (signedLeafGate ctrl φ x z) := by
  rw [gate_eq, sequence_resources (c := ctrl.isSome)]
  · simp [signedLeafResources, gateList, LowerGateClass.signedTerms_length]
  · intro g hg
    simp only [gateList, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨xt,hx,zt,hz,rfl⟩ := hg
    exact (pair_exact h hx hz _).1 M

private theorem histogram_sequence (gs : List LowGate) :
    phaseHistogram (LowGate.sequence gs) = (gs.map fun g => phaseHistogram g).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [LowGate.sequence, phaseHistogram, ih]

private theorem sum_pairs {A B C D : Type*} [AddCommMonoid D]
    (xs : List A) (zs : List B) (mk : A → B → C) (f : C → D) :
    ((xs.flatMap fun x => zs.map (mk x)).map f).sum =
      (xs.map fun x => (zs.map fun z => f (mk x z)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, List.map_map, Function.comp_def]

private theorem sum_termWeights {D : Type*} [AddCommMonoid D] (f : ℤ → D)
    (w : ℕ) (qs : List ℕ) (start : ℕ) :
    ((signedTermsAux w start qs).map fun t => f t.2).sum =
      ∑ j ∈ Finset.range qs.length, f (signedBitWeight w (start+j)) := by
  induction qs generalizing start with
  | nil => simp [signedTermsAux]
  | cons q qs ih =>
    simp only [signedTermsAux, List.map_cons, List.sum_cons, List.length_cons,
      Finset.sum_range_succ', ih, Nat.add_zero]
    rw [add_comm (f (signedBitWeight w start))]
    apply congrArg (· + f (signedBitWeight w start))
    exact Finset.sum_congr rfl fun j _ => by simp [Nat.add_assoc, Nat.add_comm 1 j]

private theorem sum_terms {D : Type*} [AddCommMonoid D] (f : ℤ → D) (x : ExtReg) :
    ((signedTerms x).map fun t => f t.2).sum =
      ∑ i ∈ Finset.range x.width, f (signedBitWeight x.width i) := by
  simpa [signedTerms, ExtReg.width, regSize, Reg.width] using sum_termWeights f x.width x.active.qubits 0

private theorem emitted_histogram (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (h : SignedLeafWires ctrl x z) :
    phaseHistogram (signedLeafGate ctrl φ x z) = binHistogram (signedLeafBins ctrl.isSome φ x.width z.width) := by
  let F (p q : ℤ) := binHistogram (signedPairBins ctrl.isSome (φ * (p : ℚ) * (q : ℚ)) 1)
  rw [gate_eq, histogram_sequence, gateList, sum_pairs, signedLeafBins_histogram]
  calc
    _ = ((signedTerms x).map fun xt => ((signedTerms z).map fun zt => F xt.2 zt.2).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro xt hx
      apply congrArg List.sum
      apply List.map_congr_left
      intro zt hz
      exact (pair_exact h hx hz _).2
    _ = _ := by
      rw [sum_terms (fun p => ((signedTerms z).map fun zt => F p zt.2).sum)]
      exact Finset.sum_congr rfl fun i _ => sum_terms (F (signedBitWeight x.width i)) z

theorem signedLeafFrequency_eq (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (h : SignedLeafWires ctrl x z) (inv : Bool) :
    (signedLeafFrequency ctrl.isSome φ x.width z.width inv).histogram =
      phaseHistogram (signedLeafGate ctrl φ x z) inv := by
  cases inv with
  | false => simp [signedLeafFrequency, histogram_collect, emitted_histogram ctrl φ x z h]
  | true =>
    rw [show true = !false by rfl, phaseHistogram_flip]
    simp [signedLeafFrequency, histogram_inverse, histogram_collect, emitted_histogram ctrl φ x z h]

theorem signedLeafMultiplicity_eq (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (h : SignedLeafWires ctrl x z) (inv : Bool) (θ : Angle) :
    (signedLeafFrequency ctrl.isSome φ x.width z.width inv).multiplicity θ =
      (phaseHistogram (signedLeafGate ctrl φ x z) inv).count θ := by
  rw [← count_histogram, signedLeafFrequency_eq ctrl φ x z h]

end ArithmeticAQFT
