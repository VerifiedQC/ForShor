import ForShor.ShorVerification.Implementation.AF.Plan

/-!
# Ancilla-free phase products: the external dirty borrow (M5b, A10)

The shaved node of `AF/Node.lean` borrows its carry-in **internally**: the destination limb's own top
bit, excluded from the residue. The **external** variant (BUILD_SCOPE A §1.4 step 1, A10; oracle
`build_scope/oracle/pp_af.py` with `Cfg(borrow = 'external', ext = g)`, cases 36–38) borrows one wire
`g` outside both operands instead. `g` may hold any value, entangled or not. The adders take it as
their carry-in and restore it after every adder. Its static weight `−D` cancels the injected carries,
and the destination is not shrunk (`R := D`, `md := w_d`); a signed destination gets the static weight
`−2^{w_d}` on its sign bit. One external wire serves the whole node, both departures and every child
(the oracle passes the same `g` down the recursion).

* `sidePlanExt g` is `sidePlan` with that carry-in.
* `evalPPzBy`, `evalPPBy` and `nodeOpsBy` are `evalPPz`, `evalPP` and `nodeOps` with the side plan
  as a parameter. At `sidePlan` they are the existing programs, by `rfl` (`nodeOpsBy_sidePlan`).
* `nodeOpsExt g` is `nodeOpsBy (sidePlanExt g)`; `bodyOpsExt` and `cBodyOpsExt` are its bodies.

**The borrow choice.** An `ExtBorrow` names, per call (control, operands), the wire the node would
like to borrow. `extWire` keeps it only if it is **fresh**: outside both operands' owned qubits, and
not the call's control (`Fresh`). A control of the current call is therefore never lent
(`extWire_ne_ctrl`). Where no fresh wire is offered the node falls back to the internal borrow. So the
dispatcher `signedPlanExtOf` is total and needs no hypothesis on the choice. `firstFresh J` offers the
first fresh wire of a list `J` (an idle register): the flag, the exponent register, or QROAM junk
words. It lends whenever `J` has a fresh wire (`firstFresh_lends`).

The correctness of the external node is a claim for package P-AF8 (`Lowerer/AFExternal.lean`).
-/

namespace Shor
namespace AF

open Operations

/-! ## The external side plan -/

/-- The departure plan of one side with an **external** carry-in `g` (`oracle/pp_af.side_plan`,
`borrow = 'external'`): residue the whole destination limb, static weight `−D` on `g`, and `−2^{w_d}`
on the destination's sign bit when it is signed. -/
def sidePlanExt (g : ℕ) (L : List Reg) (f : List Bool) (rp : RowPlan) : SidePlan :=
  let D := L.getD rp.d Reg.empty
  let md := D.width
  let st0 : List (ℕ × ℤ) :=
    if f.getD rp.d false && decide (0 < D.width) then [(g, 0), (lastQ D, -((2 : ℤ) ^ md))]
    else [(g, 0)]
  let acc := rp.terms.foldl (sideStep L f D md) (st0, [], 0)
  ⟨accum acc.1 g (-acc.2.2), acc.2.1, D, g⟩

/-! ## The node program over a side plan -/

/-- `evalPPz` with the side plan `spf`. -/
def evalPPzBy (spf : List Reg → List Bool → RowPlan → SidePlan) (l : ℕ) (ctrl : Option ℕ)
    (a : Angle) (xs zs : Spec) : List Op :=
  match xs, zs with
  | .reg X sx, .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := a * (rp.sigma : ℚ)
          let sp := spf L f rp
          departWith id sp (tapsAgainst ctrl a (lin (.reg X sx))) ++
            callChild l ctrl a X sp.R sx false ++ retOps sp
  | .reg X sx, .reg Z sz => callChild l ctrl a X Z sx sz
  | .row _ _ _, _ => []

/-- `evalPP` with the side plan `spf`. -/
def evalPPBy (spf : List Reg → List Bool → RowPlan → SidePlan) (l : ℕ) (ctrl : Option ℕ)
    (a : Angle) (xs zs : Spec) : List Op :=
  let nx := norm xs a
  let nz := norm zs nx.2
  match nx.1 with
  | .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := nz.2 * (rp.sigma : ℚ)
          let sp := spf L f rp
          departWith id sp (tapsAgainst ctrl a (lin nz.1)) ++
            evalPPzBy spf l ctrl a (.reg sp.R false) nz.1 ++ retOps sp
  | .reg X sx => evalPPzBy spf l ctrl nz.2 (.reg X sx) nz.1

/-- `nodeOps` with the side plan `spf`. -/
def nodeOpsBy (spf : List Reg → List Bool → RowPlan → SidePlan) (k : ℕ) (pts : List Point)
    (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (W : ℕ) : List Op :=
  let xl := limbs x k W
  let zl := limbs z k W
  let fl := limbFlags k true
  (List.range pts.length).flatMap fun l =>
    let r := row k (pts.getD l (.int 0))
    evalPPBy spf l ctrl (phi * c l) (.row r xl fl) (.row r zl fl)

theorem evalPPzBy_sidePlan (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) :
    evalPPzBy sidePlan l ctrl a xs zs = evalPPz l ctrl a xs zs := by
  cases xs <;> cases zs <;> rfl

theorem evalPPBy_sidePlan (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) :
    evalPPBy sidePlan l ctrl a xs zs = evalPP l ctrl a xs zs := by
  simp only [evalPPBy, evalPP, evalPPzBy_sidePlan]
  generalize (norm xs a).1 = s
  cases s with
  | row r L f => cases planRow r f <;> rfl
  | reg X sx => rfl

/-- At the internal side plan the parametric program is the existing node program. -/
theorem nodeOpsBy_sidePlan (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (W : ℕ) : nodeOpsBy sidePlan k pts c ctrl phi x z W = nodeOps k pts c ctrl phi x z W := by
  simp only [nodeOpsBy, nodeOps, evalPPBy_sidePlan]

/-! ## The external node and its bodies -/

/-- The shaved node with one external dirty carry `g`. -/
def nodeOpsExt (g : ℕ) (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (W : ℕ) : List Op :=
  nodeOpsBy (sidePlanExt g) k pts c ctrl phi x z W

/-- The external body's ops under `T`. -/
def bodyOpsExt (T : ToomCookTable) (g : ℕ) (phi : Angle) (x z : ExtReg) : List Op :=
  nodeOpsExt g T.k T.pts (weight T x z) none phi x.active z.active (phaseLimbWidth x z T.k)

/-- The controlled external body's ops. -/
def cBodyOpsExt (T : ToomCookTable) (g ctrl : ℕ) (phi : Angle) (x z : ExtReg) : List Op :=
  nodeOpsExt g T.k T.pts (weight T x z) (some ctrl) phi x.active z.active (phaseLimbWidth x z T.k)

/-! ## The borrow choice -/

/-- Per call (control or none, operands): the wire the node asks to borrow, if any. -/
abbrev ExtBorrow := Option ℕ → ExtReg → ExtReg → Option ℕ

/-- A wire `g` may be lent to the call `(c, x, z)`: it is outside both operands' owned qubits and is
not the call's control. -/
def Fresh (c : Option ℕ) (x z : ExtReg) (g : ℕ) : Bool :=
  !(x.ownedQubits.contains g) && !(z.ownedQubits.contains g) && c != some g

/-- The wire actually borrowed: the choice, kept only if it is fresh. -/
def extWire (β : ExtBorrow) (c : Option ℕ) (x z : ExtReg) : Option ℕ :=
  (β c x z).filter (Fresh c x z)

/-- Borrow from an idle register `J`: its first wire fresh for the call. -/
def firstFresh (J : List ℕ) : ExtBorrow := fun c x z => J.find? (Fresh c x z)

/-- No external borrow: every node borrows internally. -/
def noBorrow : ExtBorrow := fun _ _ _ => none

theorem extWire_fresh {β : ExtBorrow} {c : Option ℕ} {x z : ExtReg} {g : ℕ}
    (h : extWire β c x z = some g) : Fresh c x z g = true := by
  unfold extWire at h
  cases hb : β c x z with
  | none => simp [hb] at h
  | some g' =>
      rw [hb] at h
      by_cases hf : Fresh c x z g' = true
      · simp [Option.filter, hf] at h
        subst h; exact hf
      · simp [Option.filter, hf] at h

/-- A borrowed wire is outside both operands. -/
theorem extWire_outside {β : ExtBorrow} {c : Option ℕ} {x z : ExtReg} {g : ℕ}
    (h : extWire β c x z = some g) : g ∉ x.ownedQubits ∧ g ∉ z.ownedQubits := by
  have hf := extWire_fresh h
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> simp_all [Fresh]

/-- **Controls of the current call are never lent.** -/
theorem extWire_ne_ctrl (β : ExtBorrow) (ctrl : ℕ) (x z : ExtReg) :
    extWire β (some ctrl) x z ≠ some ctrl := by
  intro h
  have hf := extWire_fresh h
  simp [Fresh] at hf

theorem extWire_noBorrow (c : Option ℕ) (x z : ExtReg) : extWire noBorrow c x z = none := rfl

/-- `firstFresh J` lends a wire of `J` whenever `J` has a wire fresh for the call. -/
theorem firstFresh_lends {J : List ℕ} {c : Option ℕ} {x z : ExtReg}
    (h : ∃ q ∈ J, Fresh c x z q = true) : ∃ g ∈ J, extWire (firstFresh J) c x z = some g := by
  obtain ⟨g, hg⟩ : ∃ g, J.find? (Fresh c x z) = some g :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr h)
  refine ⟨g, List.mem_of_find?_eq_some hg, ?_⟩
  have hf : Fresh c x z g = true := List.find?_some hg
  simp [extWire, firstFresh, hg, Option.filter, hf]

/-! ## The dispatcher with an external borrow -/

/-- The node's ops: the external body where a fresh wire is offered, else the internal body. -/
def extOps (T : ToomCookTable) (β : ExtBorrow) (phi : Angle) (x z : ExtReg) : List Op :=
  match extWire β none x z with
  | some g => bodyOpsExt T g phi x z
  | none => bodyOps T phi x z

/-- The controlled node's ops. -/
def cExtOps (T : ToomCookTable) (β : ExtBorrow) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : List Op :=
  match extWire β (some ctrl) x z with
  | some g => cBodyOpsExt T g ctrl phi x z
  | none => cBodyOps T ctrl phi x z

/-- The ancilla-free dispatcher with external borrows (`AF.signedPlanOf`, with `extOps` in place of
`bodyOps`). Every child asks `β` again on its own operands. -/
def signedPlanExtOf (P : ShorLoweringPolicy) (β : ExtBorrow) (phi : Angle) (x z : ExtReg) (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | none, _ => PhaseLoweringPlan.signedBase phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.signedBy phi x z (opsGate (extOps T β phi x z))
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _hlt => signedPlanExtOf P β θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (extOps T β phi x z))
      else PhaseLoweringPlan.signedBase phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The controlled dispatcher with external borrows. -/
def cSignedPlanExtOf (P : ShorLoweringPolicy) (β : ExtBorrow) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | none, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.cSignedBy ctrl phi x z (opsGate (cExtOps T β ctrl phi x z))
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (fun _l c θ X Z _hlt => cSignedPlanExtOf P β c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (cExtOps T β ctrl phi x z))
      else PhaseLoweringPlan.cSignedBase ctrl phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The ancilla-free plan with external borrows. -/
def signedPlanExt (P : ShorLoweringPolicy) (β : ExtBorrow) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  signedPlanExtOf P β phi x z (phaseInputSize x z) _ rfl

/-- The controlled plan with external borrows. -/
def cSignedPlanExt (P : ShorLoweringPolicy) (β : ExtBorrow) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  cSignedPlanExtOf P β ctrl phi x z (phaseInputSize x z) _ rfl

end AF
end Shor
