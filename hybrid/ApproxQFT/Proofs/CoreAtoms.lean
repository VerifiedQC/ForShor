import ApproxQFT.Proofs.FourierSummary
import ApproxQFT.Integration.ArithmeticLowering

namespace ArithmeticAQFT.CoreAtoms
open Shor Operations SignedPhaseSummary

/-- The unsigned controlled wrapper emits the signed center with an extra bit on each side. -/
theorem controlledProduct_models (P : ShorLoweringPolicy) (ctrl : ℕ) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (h : Policy.GateWorkspaceOK P (Gate.CPhaseProdUsing ctrl φ x z ws)) :
    Models (unsignedProductSummary P true φ x.width z.width) P
      (Policy.lowerGate P (Gate.CPhaseProdUsing ctrl φ x z ws) h) := by
  have hw : Policy.CWorkspaceOK P ctrl (ws.xExt.grow 1) (ws.zExt.grow 1) := h.2.2.1
  let g := Policy.lowerCSignedPhaseProd P ctrl φ (ws.xExt.grow 1) (ws.zExt.grow 1)
  have hv := CanonicalPhase.resources_eq P (some ctrl) φ _ _ hw
  have hf := CanonicalPhase.histogram_eq P (some ctrl) φ _ _ hw false
  rw [ExtReg.width_grow _ _ ws.xExt_canGrow, ExtReg.width_grow _ _ ws.zExt_canGrow] at hv hf
  change (canonicalPhaseSummary P true (x.width+1) (z.width+1)).resources =
    LowGate.resources P.resourceModel g at hv
  change ((canonicalPhaseSummary P true (x.width+1) (z.width+1)).frequency.push φ).histogram =
    phaseHistogram g at hf
  refine ⟨?_, ?_⟩
  · change _ = ({} : GateResources).seq (({} : GateResources).seq
      ((LowGate.resources P.resourceModel g).seq (({} : GateResources).seq {})))
    rw [← hv]
    simp [unsignedProductSummary, SignedPhaseSummary.scale, GateResources.seq]
  · change _ = 0 + (0 + (phaseHistogram g + (0+0)))
    simp only [zero_add, add_zero]
    exact hf

theorem product_models (P : ShorLoweringPolicy) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (h : Policy.GateWorkspaceOK P (Gate.PhaseProdUsing φ x z ws)) :
    Models (unsignedProductSummary P false φ x.width z.width) P
      (Policy.lowerGate P (Gate.PhaseProdUsing φ x z ws) h) :=
  unsignedProductSummary_models P φ ws h.2.2.1

private abbrev Price (r : GateResources) (P : ShorLoweringPolicy) (g : LowGate) :=
  Models (priced r) P g

private theorem Price.seq {a b P g u} (ha : Price a P g) (hb : Price b P u) :
    Price (a.seq b) P (.seq g u) := by
  refine ⟨congrArg₂ GateResources.seq ha.resources hb.resources, ?_⟩
  change 0 = phaseHistogram g + phaseHistogram u
  rw [← ha.histogram, ← hb.histogram]
  rfl

private theorem Price.adj {a P g} (ha : Price a P g) : Price a P (.adj g) := by
  refine ⟨ha.resources, ?_⟩
  rw [phaseHistogram_adjoint, ← ha.histogram]
  rfl

theorem hadamards_models (P : ShorLoweringPolicy) (r : Reg)
    (h : Policy.GateWorkspaceOK P (H_reg r)) :
    Models (priced {h := r.width}) P (Policy.lowerGate P (H_reg r) h) := by
  have fold (l : List ℕ) (U : Gate) (n : ℕ) (hU : Policy.GateWorkspaceOK P U)
      (hu : Price {h := n} P (Policy.lowerGate P U hU))
      (hw : Policy.GateWorkspaceOK P (l.foldl (fun acc q => Gate.seq (.H q) acc) U)) :
      Price {h := l.length + n} P (Policy.lowerGate P _ hw) := by
    induction l generalizing n U with
    | nil => simpa using hu
    | cons q qs ih =>
      have hp : Price { h := 1 + n } P (Policy.lowerGate P (.seq (.H q) U) ⟨trivial,hU⟩) :=
        Price.seq (Models.hadamard P q) hu
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 n] using
        ih (.seq (.H q) U) (1+n) ⟨trivial,hU⟩ hp hw
  simpa [H_reg, regQubits, Reg.width] using fold (regQubits r) .id 0 trivial (Models.id P) h

/-- Only the set bits that fit the destination actually produce CNOTs. -/
def copyCount (dst : ExtReg) (bits : List ℕ) := (bits.filter (· < dst.width)).length

theorem copy_models (P : ShorLoweringPolicy) (dst : ExtReg) (ctrl : ℕ) (bits : List ℕ) :
    Models (priced {cnot := copyCount dst bits}) P (lowerCopyBitPowers dst ctrl bits) := by
  induction bits with
  | nil => exact Models.id P
  | cons i bits ih =>
    by_cases hi : i < dst.width
    · rw [lowerCopyBitPowers, dite_eq_left hi]
      have hc (q : ℕ) : Price {cnot := 1} P (.CNOT ctrl q) := ⟨rfl,rfl⟩
      rw [show copyCount dst (i :: bits) = 1 + copyCount dst bits by
        simp only [copyCount, List.filter_cons, decide_eq_true hi, ↓reduceIte, List.length_cons]
        omega]
      exact Price.seq (hc _) ih
    · rw [lowerCopyBitPowers, dite_eq_right hi]
      simpa only [copyCount, List.filter_cons, decide_eq_false hi, Bool.false_eq_true, ↓reduceIte] using ih

/-- Macro cost of the compare/subtract block. Both constant preparations are uncomputed. -/
def step3Price (P : ShorLoweringPolicy) (N : ℕ) (data scratch : ExtReg) :=
  let copy : GateResources := { cnot := copyCount scratch N.bitIndices }
  let negation := negateResourcesFor P.negation scratch
  let add := cuccaroModAddResources scratch.width
  let cmpPrep := ({x := 1} : GateResources).seq (copy.seq negation)
  let subPrep := ({cnot := 1} : GateResources).seq (copy.seq negation)
  let diff := ({} : GateResources).seq (add.seq {})
  let toggle := ({x := 1} : GateResources).seq {cnot := 1}
  (cmpPrep.seq (diff.seq (toggle.seq (diff.seq cmpPrep)))).seq
    (subPrep.seq ((cuccaroModAddResources data.width).seq subPrep))

theorem step3_models (P : ShorLoweringPolicy) (N : ℕ) (data scratch : ExtReg) (flag : ℕ)
    (h : Policy.GateWorkspaceOK P (step3 N data scratch flag)) :
    Models (priced (step3Price P N data scratch)) P (Policy.lowerGate P _ h) := by
  have x (q : ℕ) : Price {x := 1} P (.X q) := ⟨rfl,rfl⟩
  have cx (q t : ℕ) : Price {cnot := 1} P (.CNOT q t) := ⟨rfl,rfl⟩
  have ng : Price (negateResourcesFor P.negation scratch) P (.Negate scratch) := ⟨rfl,rfl⟩
  have add (d s : ExtReg) : Price (cuccaroModAddResources d.width) P
      (.AddScaled d s false 0) := ⟨rfl,rfl⟩
  have ext : Price {} P (.zeroExtend data 1) := ⟨rfl,rfl⟩
  have dealloc : Price {} P (.zeroDealloc data 1) := ⟨rfl,rfl⟩
  let q := constArithmeticUnitQubit scratch h.1.scratch_can_grow
  have copy := copy_models P scratch q N.bitIndices
  have prep := Price.seq (x q) (Price.seq copy ng)
  have subPrep := Price.seq (cx flag q) (Price.seq copy ng)
  have diff := Price.seq ext (Price.seq (add scratch (data.grow 1)) dealloc)
  exact Price.seq (Price.seq prep (Price.seq diff (Price.seq (Price.seq (x flag) (cx _ flag))
    (Price.seq (Price.adj diff) (Price.adj prep))))) (Price.seq subPrep
      (Price.seq (add data scratch) (Price.adj subPrep)))

def differencePrice (P : ShorLoweringPolicy) (work scratch : ExtReg) :=
  ({} : GateResources).seq ((negateResourcesFor P.negation scratch).seq
    ((cuccaroModAddResources (shiftedAddWidth scratch.width (regSize work.active))).seq {}))

theorem difference_models (P : ShorLoweringPolicy) (data work scratch : ExtReg)
    (hd : data.CanGrow 1) (h : Policy.GateWorkspaceOK P (cmpLtNWDifference data work scratch hd)) :
    Models (priced (differencePrice P work scratch)) P (Policy.lowerGate P _ h) := by
  exact ⟨rfl,rfl⟩

end ArithmeticAQFT.CoreAtoms
