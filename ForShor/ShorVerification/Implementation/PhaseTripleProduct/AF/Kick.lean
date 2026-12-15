import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.Emit.Reflect.AFPTPTargets

/-!
# The ancilla-free PhaseTripleProduct in kick form (B-PTP, COMPAT_GAPS #10p; lane B)

`PTP.AF.lower Pt L` (P-AF6) is the AF PTP circuit: the Toffoli-free CPhase-grid leaf, and nodes whose PT1–PT3
slices are **controlled** AF phase products (with controlled compensation taps), PT4 the child triple product. Its
phases are `CPhase` gates, the PP children `L.lowerSignedPhaseProd`. This module is the same program in **kick form**
(lane K's `KickForm` / `KickLower`, read-only here), so `catalyticB2` / `adaptiveB3` / `uniform` / `cma` reach the
PTP board:

* **Leaf** (`leafK3`): the PTP leaf's three CPhase grids are each a `KickForm.leafK` grid: for every `(i, j)`,
  `CNOT(xᵢ → yⱼ)`, the one-row grid `yⱼ × Z` at `−t/2` (`t = a·wxᵢ·wyⱼ`), `CNOT(xᵢ → yⱼ)`; then `X × Z` at `a·Σwy/2`
  and `Y × Z` at `a·Σwx/2`. Uncontrolled: no transient.
* **Node** (`pointStepsK`): `pointSteps` with each controlled slice the kick-form evaluated product
  (`KickForm.evalPPK` / `callChildK`) **realised under its control bit `b`** (`realise cfg (some b)`: the `and` form,
  `t = b ∧ ·`, a block on the transient `cfg.t`), its child products expanded by lane K's `prodOps` (the PP policy's
  kick form). Departures and returns are the same CNOT/Toffoli adders.
* `lowerFuelKW wt Pt Pp cfg`: the fuelled recursion of `PTP.AF.lowerFuelW` (weights as a parameter, so it is
  computable); `lowerKW`, and `lowerK` at the real weights (`PTP.AF.weight`).
* `circuitK r …`: the stream as gates (`KickLower.opsLow r`): the gadgets on the run's catalyst, or the exact
  phase oracle (`r = .exact`, AF-B3's circuit).

**Qubits.** Operands `3n`, plus the transient (no idle flag on the PTP board) and the catalyst with its carries'
window: `3n + 1 + |cat| (+ carries while a kick runs)`. Cells: `PTPKickTests.lean` (bit-mask simulation of the exact
circuit against `φ·⟦X⟧⟦Y⟧⟦Z⟧` on every basis state, real weights; wires and transient restored). Certificates: staged as
P-AF18.
-/

namespace Shor
namespace PTP
namespace AF
namespace PTPKick

open Operations Shor.AF Shor.AF.KickForm Shor.AF.KickLower

/-- **The PTP leaf in kick form** (the three CPhase grids of `PTP.AF.leaf`, each a `leafK` grid). -/
def leafK3 (cfg : Cfg) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) : List KOp :=
  let wx := wts X.width fx
  let wy := wts Y.width fy
  let sx : ℚ := (wx.sum : ℤ)
  let sy : ℚ := (wy.sum : ℤ)
  ((List.range X.width).flatMap fun i => (List.range Y.width).flatMap fun j =>
      let t : ℚ := a * (wx.getD i 0 : ℚ) * (wy.getD j 0 : ℚ)
      [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)] ++
        realise cfg none (leafK (-t / 2) (bitReg (qAt Y.qubits j)).active Z false fz) ++
        [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)]) ++
    realise cfg none (leafK (a * sy / 2) X Z fx fz) ++
    realise cfg none (leafK (a * sx / 2) Y Z fy fz)

/-- A controlled slice: the event stream realised under control `b`, its child products expanded through the PP
policy's kick form (lane K's `prodOps`). -/
def slice (Pp : ShorLoweringPolicy) (cfg : Cfg) (b : ℕ) (evs : List Ev) : List KOp :=
  expandAux (fun _ c θ X Z => prodOps Pp .bands cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0
    (realise cfg (some b) evs)

/-- One step of a kick-form node: a realised stream, or a child triple product. -/
inductive StepK where
  | ops (o : List KOp)
  | child3 (θ : Angle) (X Y Z : Reg) (fx fy fz : Bool)

/-- The point program in kick form (`PTP.AF.pointSteps` with kick-form slices). -/
def pointStepsK (Pp : ShorLoweringPolicy) (cfg : Cfg) (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg)
    (gx gy gz : List Bool) : List StepK :=
  match support r with
  | [j] =>
      [.child3 (a * ((r.getD j 0 : ℤ) : ℚ) ^ 3) (Xl.getD j Reg.empty) (Yl.getD j Reg.empty)
        (Zl.getD j Reg.empty) (gx.getD j false) (gy.getD j false) (gz.getD j false)]
  | _ =>
      match planRow r gx, planRow r gy, planRow r gz with
      | some px, some py, some pz =>
          let ax := a * (px.sigma : ℚ)
          let ay := ax * (py.sigma : ℚ)
          let az := ay * (pz.sigma : ℚ)
          let spx := sidePlan Xl gx px
          let spy := sidePlan Yl gy py
          let spz := sidePlan Zl gz pz
          let lift : Op → StepK := fun o => .ops (realise cfg none [.op o])
          departWith lift spx (fun b γ =>
              [.ops (slice Pp cfg b (evalPPK 0 (some b) (ax * γ) (.row r Yl gy) (.row r Zl gz)))]) ++
            departWith lift spy (fun b γ =>
              [.ops (slice Pp cfg b (evalPPK 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz)))]) ++
            departWith lift spz (fun b γ =>
              [.ops (slice Pp cfg b (callChildK 0 (some b) (az * γ) spx.R spy.R false false))]) ++
            [.child3 az spx.R spy.R spz.R false false false] ++
            (retOps spz ++ retOps spy ++ retOps spx).map lift
      | _, _, _ => []

/-- The node program in kick form, weights `w`. -/
def nodeStepsKW (w : ℕ → ℚ) (Pp : ShorLoweringPolicy) (cfg : Cfg) (T : PTPTable) (W : ℕ) (a : Angle)
    (X Y Z : Reg) (fx fy fz : Bool) : List StepK :=
  let Xl := Shor.AF.limbs X T.k W
  let Yl := Shor.AF.limbs Y T.k W
  let Zl := Shor.AF.limbs Z T.k W
  (List.range T.pts.length).flatMap fun l =>
    pointStepsK Pp cfg (a * w l) (row T.k (T.pts.getD l (.int 0))) Xl Yl Zl
      (limbFlags T.k fx) (limbFlags T.k fy) (limbFlags T.k fz)

/-- **The kick-form PTP stream** with fuel (the recursion of `PTP.AF.lowerFuelW`). -/
def lowerFuelKW (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) :
    ℕ → Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp
  | 0, a, X, Y, Z, fx, fy, fz => leafK3 cfg a X Y Z fx fy fz
  | fuel + 1, a, X, Y, Z, fx, fy, fz =>
      match Pt.choose (max X.width (max Y.width Z.width)) with
      | none => leafK3 cfg a X Y Z fx fy fz
      | some T =>
          let W := limbWidth3 ![X.width, Y.width, Z.width] T.k
          if W < 1 then leafK3 cfg a X Y Z fx fy fz
          else
            (nodeStepsKW (wt T W) Pp cfg T W a X Y Z fx fy fz).flatMap fun
              | .ops o => o
              | .child3 θ X' Y' Z' gx gy gz => lowerFuelKW wt Pt Pp cfg fuel θ X' Y' Z' gx gy gz

/-- The kick-form PTP stream on three signed registers, weights `wt`. -/
def lowerKW (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) (φ : Angle)
    (X Y Z : Reg) : List KOp :=
  lowerFuelKW wt Pt Pp cfg (X.width + Y.width + Z.width + 1) φ X Y Z true true true

/-- **The kick-form PTP stream at the real weights.** -/
noncomputable def lowerK (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) (φ : Angle) (X Y Z : Reg) :
    List KOp :=
  lowerKW (fun T W l => weight T W l) Pt Pp cfg φ X Y Z

/-- **The kick-form PTP circuit** (`r`: gadgets on the run's catalyst, or the exact oracle). -/
noncomputable def circuitK (r : Realisation) (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) (φ : Angle)
    (X Y Z : Reg) : LowGate :=
  opsLow r (lowerK Pt Pp cfg φ X Y Z)

/-- The PTP board's kick layout: catalyst and carries above the three operands, a fresh transient (no idle flag). -/
def layout (n catW carW : ℕ) : KLayout := KLayout.above (3 * n) catW carW none

end PTPKick
end AF
end PTP
end Shor
