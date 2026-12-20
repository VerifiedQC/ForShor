import ApproxQFT.RecursivePhaseSummary

namespace ArithmeticAQFT.SignedPhaseSummary

open Shor Operations

/-- Denotation against an actual circuit at the supplied rational angle. -/
structure Agrees (s : SignedPhaseSummary) (P : ShorLoweringPolicy) (φ : Angle) (g : LowGate) : Prop where
  vector : s.resources = LowGate.resources P.resourceModel g
  phases : (s.frequency.push φ).histogram = phaseHistogram g

theorem Agrees.seq {s t P φ g h} (hs : Agrees s P φ g) (ht : Agrees t P φ h) :
    Agrees (s.seq t) P φ (.seq g h) := by
  constructor
  · exact congrArg₂ GateResources.seq hs.vector ht.vector
  · change ((t.frequency.union s.frequency).push φ).histogram = phaseHistogram g + phaseHistogram h
    rw [PhaseFrequency.histogram_push, PhaseFrequency.histogram_union, add_comm t.frequency.histogram,
      Multiset.map_add, ← PhaseFrequency.histogram_push, ← PhaseFrequency.histogram_push, hs.phases, ht.phases]

theorem Agrees.scale {s P φ q g} (hs : Agrees s P (φ*q) g) : Agrees (scale q s) P φ g :=
  ⟨hs.vector, (PhaseFrequency.histogram_push_push φ q s.frequency).trans hs.phases⟩

theorem agrees_bookkeeping {P n U} (p : PhaseLoweringPlan P n U) (hb : BookkeepingGate U) (φ : Angle) :
    Agrees (priced { cnot := bookkeepingGateCost U }) P φ (lowerGateRec p) := by
  induction p with
  | seq u v hu hv =>
    obtain ⟨h₁,h₂⟩ := hb
    exact (hu h₁).seq (hv h₂)
  | id | zeroExtend | signExtend | zeroDealloc | signDealloc =>
    constructor
    · rfl
    · rfl
  | _ => contradiction

private theorem allocCost {k} (i : Fin k) (s d : ExtReg) :
    bookkeepingGateCost (allocChunkGate i s d) = if isTopChunk i then extraDelta s d else 0 := by
  by_cases hz : extraDelta s d = 0 <;> by_cases ht : isTopChunk i <;>
    simp [allocChunkGate, hz, ht, bookkeepingGateCost]

private theorem deallocCost {k} (i : Fin k) (s d : ExtReg) :
    bookkeepingGateCost (deallocChunkGate i s d) = if isTopChunk i then extraDelta s d else 0 := by
  by_cases hz : extraDelta s d = 0 <;> by_cases ht : isTopChunk i <;>
    simp [deallocChunkGate, hz, ht, bookkeepingGateCost]

/-- Exactly one signed chunk per operand contributes on each pass. -/
theorem bookkeepingPasses {k} (hk : 0 < k) (s d : LayoutState k) :
    let last : Fin k := ⟨k-1, by omega⟩
    let D := extraDelta (s.xslot last) (d.xslot last) + extraDelta (s.zslot last) (d.zslot last)
    bookkeepingGateCost (compileSignedAllocations k s d) = D ∧
    bookkeepingGateCost (compileSignedDeallocations k s d) = D := by
  dsimp only
  let last : Fin k := ⟨k-1, by omega⟩
  let D := extraDelta (s.xslot last) (d.xslot last) + extraDelta (s.zslot last) (d.zslot last)
  suffices aux : ∀ (m : ℕ) (hm : m ≤ k),
      bookkeepingGateCost (compileSignedAllocationsAux s d m hm) = (if m = k then D else 0) ∧
      bookkeepingGateCost (compileSignedDeallocationsAux s d m hm) = (if m = k then D else 0) by
    simpa [compileSignedAllocations, compileSignedDeallocations, D, last] using aux k le_rfl
  intro m
  induction m with
  | zero => intro hm; simp [compileSignedAllocationsAux, compileSignedDeallocationsAux,
      bookkeepingGateCost, Nat.ne_of_lt hk]
  | succ m ih =>
    intro hm
    have hm' : m < k := by omega
    obtain ⟨ha,hd⟩ := ih hm'.le
    simp [hm'.ne] at ha hd
    simp only [compileSignedAllocationsAux, compileSignedDeallocationsAux, bookkeepingGateCost,
      ha, hd, allocCost, deallocCost, zero_add, add_zero, isTopChunk]
    by_cases he : m+1 = k
    · have hi : (⟨m, hm'⟩ : Fin k) = last := Fin.ext (by dsimp [last]; omega)
      simp [he, hi, D, Nat.add_comm]
    · simp [he]

theorem negationPrice_eq (m : NegationMethod) (r : ExtReg) :
    negationPrice m r.width = negateResourcesFor m r := by cases m <;> rfl


private theorem agreesShift {P φ g s} (hs : Agrees s P φ g) (r : ExtReg) (n : ℕ) :
    Agrees s P φ (.seq (.ShiftL r n) g) ∧ Agrees s P φ (.seq (.ShiftR r n) g) := by
  have vz : ∀ t : GateResources, GateResources.seq {} t = t := by
    intro t; cases t; simp [GateResources.seq]
  constructor <;> constructor
  · exact hs.vector.trans (vz _).symm
  · simpa [phaseHistogram] using hs.phases
  · exact hs.vector.trans (vz _).symm
  · simpa [phaseHistogram] using hs.phases

private theorem agreesNegate {P : ShorLoweringPolicy} {φ w} (r : ExtReg) (hw : r.width = w) :
    Agrees (priced (negationPrice P.negation w)) P φ (.Negate r) := by
  subst w
  exact ⟨negationPrice_eq _ _, rfl⟩

private theorem agreesAddScaled {P : ShorLoweringPolicy} {φ w} (dst src : ExtReg)
    (negSrc : Bool) (sh : ℕ) (hw : dst.width = w) :
    Agrees (priced (cuccaroModAddResources (shiftedAddWidth w sh))) P φ (.AddScaled dst src negSrc sh) := by
  subst w
  exact ⟨rfl,rfl⟩

/-- The two dependent builders share their opcode cases. Only the phase callback
has a different gate index. -/
local macro "proveAnnotatedBody" ops:ident st:ident hx:ident hz:ident hc:ident
    angle:ident coeff:ident : tactic => `(tactic|
  induction ($ops) with
  | nil => exact ⟨rfl,rfl⟩
  | cons head tail ih =>
    obtain ⟨op,term⟩ := head
    cases op with
    | shiftL i l => exact (agreesShift (agreesShift ih (($st).zslot i) l).1 (($st).xslot i) l).1
    | shiftR i l => exact (agreesShift (agreesShift ih (($st).zslot i) l).2 (($st).xslot i) l).2
    | negate i => exact (agreesNegate _ ($hx i)).seq ((agreesNegate _ ($hz i)).seq ih)
    | addScaled d s negSrc l =>
      exact (agreesAddScaled _ _ negSrc l ($hx d)).seq ((agreesAddScaled _ _ negSrc l ($hz d)).seq ih)
    | phaseProduct i =>
      cases term with
      | none => exact ih
      | some j => exact ($hc i ($angle * $coeff j)).scale.seq ih)

theorem agreesBody {P : ShorLoweringPolicy} {k : ℕ} {hk : 1 < k} {w n : ℕ}
    (φ : Angle) (coeff : Fin (q k) → ℚ) (st : LayoutState k)
    (child : SignedPhaseSummary)
    (rec : ∀ (i : Fin k) (θ : Angle), PhaseLoweringPlan P n
      (Gate.SignedPhaseProd θ (st.xslot i) (st.zslot i)))
    (hx : ∀ i, (st.xslot i).width = w) (hz : ∀ i, (st.zslot i).width = w)
    (hc : ∀ i θ, Agrees child P θ (lowerGateRec (rec i θ))) (ops : List (AnnotatedOp k)) :
    Agrees (body P.negation w coeff child ops) P φ
      (lowerGateRec (planCompileAnnotatedOpsToSignedGateAux (hk := hk) n φ coeff st rec ops)) := by
  proveAnnotatedBody ops st hx hz hc φ coeff

theorem agreesCBody {P : ShorLoweringPolicy} {k : ℕ} {hk : 1 < k} {w n : ℕ}
    (ctrl : ℕ) (φ : Angle) (coeff : Fin (q k) → ℚ) (st : LayoutState k)
    (child : SignedPhaseSummary)
    (rec : ∀ (i : Fin k) (θ : Angle), PhaseLoweringPlan P n
      (Gate.CSignedPhaseProd ctrl θ (st.xslot i) (st.zslot i)))
    (hx : ∀ i, (st.xslot i).width = w) (hz : ∀ i, (st.zslot i).width = w)
    (hc : ∀ i θ, Agrees child P θ (lowerGateRec (rec i θ))) (ops : List (AnnotatedOp k)) :
    Agrees (body P.negation w coeff child ops) P φ
      (lowerGateRec (planCompileAnnotatedOpsToCSignedGateAux (hk := hk) n ctrl φ coeff st rec ops)) := by
  proveAnnotatedBody ops st hx hz hc φ coeff

end ArithmeticAQFT.SignedPhaseSummary
