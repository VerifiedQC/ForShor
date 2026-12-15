import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.AF.Node

/-!
# Ancilla-free phase triple product: circuit and statements (D16, J4)

A separate lowering beside `PTP.PolicyImplD`; no existing PhaseTripleProduct definition or proof
changes. The construction is BUILD_SCOPE A §2.1 (leaf) and A §9.1 (node), oracle
`build_scope/oracle/ptp_af.py`:

* **Leaf** (A §2.1): Toffoli-free and ancilla-free. With `xᵢ yⱼ = (xᵢ + yⱼ − (xᵢ ⊕ yⱼ))/2`: for every
  `(i, j)`, `CNOT(xᵢ → yⱼ)`, a `CPhase(yⱼ, z_d)` for every `d`, `CNOT(xᵢ → yⱼ)`; then the `xᵢ z_d` and
  `yⱼ z_d` terms as `CPhase`s. `w_x w_y w_z + w_x w_z + w_y w_z` `CPhase`, `2 w_x w_y` CNOT, no Toffoli.
* **Node** (A §9.1, PT1–PT5), per point with a multi-entry row: x departs, and on every x overflow
  bit `b` the **controlled evaluated product** of `(r·y, r·z)` runs, controlled by `b`, inside `b`'s
  window (PT1); y departs, on every y overflow bit the controlled product of `(R_x, r·z)` (PT2); z
  departs, on every z overflow bit the controlled product of the residues `(R_x, R_y)` (PT3); the child
  triple product on the three residues (PT4); the returns (PT5). A single-entry row recurses on its
  limb triple.
* **Conventions.** The controlled products are the ancilla-free PP node program (`AF.evalPP`) with
  the S convention: every child is a controlled `CSignedPhaseProd` preceded by **controlled
  compensation taps** (HG7-11), lowered by a phase-product lowerer `L`. The PTP children use sign
  **flags** (the U convention) on the unsigned residues, inside this implementation.

The lowering is a function with explicit fuel (each level shrinks every operand, so fuel
`w_x + w_y + w_z + 1` is never exhausted). Its interpolation weights are those of `PTPTable.coeff`
at the node's limb width (noncomputable, as `PTPTable.coeff` is); the gate structure does not depend
on them.

The claims (P-AF6) are stated below as `Prop` definitions: exactness on every state for three
disjoint registers, with `L` an ancilla-free lowerer (`LowerCorrectStmt`), and the qubit bound: the
circuit touches only the three operands, so `3n` qubits (`QubitsStmt`).
-/

namespace Shor
namespace PTP
namespace AF

open Operations Shor.AF Matrix

/-! ## The leaf -/

/-- The ancilla-free PTP leaf on operands read with sign flags `fx`, `fy`, `fz` (A §2.1). -/
def leaf (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) : LowGate :=
  let wx := wts X.width fx
  let wy := wts Y.width fy
  let wz := wts Z.width fz
  let sx : ℚ := (wx.sum : ℤ)
  let sy : ℚ := (wy.sum : ℤ)
  LowGate.sequence (
    ((List.range X.width).flatMap fun i => (List.range Y.width).flatMap fun j =>
      let t : ℚ := a * (wx.getD i 0 : ℚ) * (wy.getD j 0 : ℚ)
      [LowGate.CNOT (qAt X.qubits i) (qAt Y.qubits j)] ++
        ((List.range Z.width).map fun d =>
          LowGate.CPhase (qAt Y.qubits j) (qAt Z.qubits d) (-t * (wz.getD d 0 : ℚ) / 2)) ++
        [LowGate.CNOT (qAt X.qubits i) (qAt Y.qubits j)]) ++
    ((List.range X.width).flatMap fun i => (List.range Z.width).map fun d =>
      LowGate.CPhase (qAt X.qubits i) (qAt Z.qubits d)
        (a * (wx.getD i 0 : ℚ) * (wz.getD d 0 : ℚ) * sy / 2)) ++
    ((List.range Y.width).flatMap fun j => (List.range Z.width).map fun d =>
      LowGate.CPhase (qAt Y.qubits j) (qAt Z.qubits d)
        (a * (wy.getD j 0 : ℚ) * (wz.getD d 0 : ℚ) * sx / 2)))

/-! ## The node program -/

/-- One step of a node: an ancilla-free op, or a child triple product with sign flags. -/
inductive Step where
  | op (o : Shor.AF.Op)
  | child3 (θ : Angle) (X Y Z : Reg) (fx fy fz : Bool)

/-- The low-level gate of an op, with children lowered by `L` and taps by the naive leaf. -/
def opLow (L : PhaseProductLowerer) : Shor.AF.Op → LowGate
  | .cnot c t => LowGate.CNOT c t
  | .tof a b t => LowGate.Toffoli a b t
  | .tap θ a b => LowGate.Naive_SignedPhaseProd θ (bitReg a) (bitReg b)
  | .ctap θ c a b => LowGate.Naive_CSignedPhaseProd c θ (bitReg a) (bitReg b)
  | .child _ θ X Z => L.lowerSignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
  | .cchild _ c θ X Z => L.lowerCSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)

/-- The point program of one point with row `r` (A §9.1, `oracle/ptp_af.ptp_point`). -/
def pointSteps (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool) :
    List Step :=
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
          departWith Step.op spx (fun b γ =>
              (evalPP 0 (some b) (ax * γ) (.row r Yl gy) (.row r Zl gz)).map Step.op) ++
            departWith Step.op spy (fun b γ =>
              (evalPP 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz)).map Step.op) ++
            departWith Step.op spz (fun b γ =>
              (callChild 0 (some b) (az * γ) spx.R spy.R false false).map Step.op) ++
            [.child3 az spx.R spy.R spz.R false false false] ++
            (retOps spz ++ retOps spy ++ retOps spx).map Step.op
      | _, _, _ => []

/-- Interpolation weight of point `l` at limb width `W`: `PTPTable.coeff` with its radix
`2 ^ limbWidth n k` replaced by `2 ^ W` (the two agree at `W = limbWidth n T.k`). -/
noncomputable def weight (T : PTPTable) (W l : ℕ) : ℚ :=
  if h : l < T.pts.length then
    ((fun j : Fin T.pts.length => ((2 : ℚ) ^ W) ^ (j : ℕ)) ᵥ*
      (ToomCookMath.interpMatrix (pointRowQ T.pts.length)
        (fun i : Fin T.pts.length => T.pts.get i))⁻¹) ⟨l, h⟩
  else 0

/-- The node program of table `T` at limb width `W`. -/
noncomputable def nodeSteps (T : PTPTable) (W : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    List Step :=
  let Xl := limbs X T.k W
  let Yl := limbs Y T.k W
  let Zl := limbs Z T.k W
  (List.range T.pts.length).flatMap fun l =>
    pointSteps (a * weight T W l) (row T.k (T.pts.getD l (.int 0))) Xl Yl Zl
      (limbFlags T.k fx) (limbFlags T.k fy) (limbFlags T.k fz)

/-- The ancilla-free PTP lowering with fuel: the policy's table at the widest operand, shaved while
the common limb width is at least one, else the leaf. -/
noncomputable def lowerFuel (Pt : PTPPolicy) (L : PhaseProductLowerer) :
    ℕ → Angle → Reg → Reg → Reg → Bool → Bool → Bool → LowGate
  | 0, a, X, Y, Z, fx, fy, fz => leaf a X Y Z fx fy fz
  | fuel + 1, a, X, Y, Z, fx, fy, fz =>
      match Pt.choose (max X.width (max Y.width Z.width)) with
      | none => leaf a X Y Z fx fy fz
      | some T =>
          let W := limbWidth3 ![X.width, Y.width, Z.width] T.k
          if W < 1 then leaf a X Y Z fx fy fz
          else
            LowGate.sequence ((nodeSteps T W a X Y Z fx fy fz).map fun
              | .op o => opLow L o
              | .child3 θ X' Y' Z' gx gy gz => lowerFuel Pt L fuel θ X' Y' Z' gx gy gz)

/-- **The ancilla-free PTP circuit** on three signed registers, phase `exp(iπφ·⟦X⟧⟦Y⟧⟦Z⟧)`. -/
noncomputable def lower (Pt : PTPPolicy) (L : PhaseProductLowerer) (φ : Angle) (X Y Z : Reg) :
    LowGate :=
  lowerFuel Pt L (X.width + Y.width + Z.width + 1) φ X Y Z true true true

/-! ## Statements (P-AF6) -/

/-- The three operands as `ExtReg`s with no reserve. -/
def regs3 (X Y Z : Reg) : Fin 3 → ExtReg := ![ExtReg.ofReg X, ExtReg.ofReg Y, ExtReg.ofReg Z]

/-- Three pairwise disjoint registers. -/
def Operands (X Y Z : Reg) : Prop := Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z

/-- **Statement (correctness).** For an admissible ancilla-free phase-product lowerer `L` (need
`(0, 0)`), a checked PTP policy and three pairwise disjoint registers, the circuit acts as the PTP
phase operator on **every** state: no clean-workspace precondition. -/
def LowerCorrectStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Pt : PTPPolicy) (L : PhaseProductLowerer) : Prop :=
  Pt.check = true → L.need = (fun _ _ => (0, 0)) → L.policy.Admissible →
    ∀ (X Y Z : Reg), Operands X Y Z →
    ∀ (φ : Angle) (U : PTPPhaseOp qs (regs3 X Y Z) φ) (ψ : qs.State),
      LowerGateClass.evalL (qs := qs) (lower Pt L φ X Y Z) ψ = U.op ψ

/-- **Statement (qubits).** If `L`'s lowered products touch only their operands (and control), the
circuit touches only the three operands: at most `3n` qubits for `n`-bit operands. -/
def QubitsStmt (Pt : PTPPolicy) (L : PhaseProductLowerer) : Prop :=
  (∀ (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerSignedPhaseProd θ x z) ⊆
        (x.active.qubits ++ z.active.qubits).toFinset) →
  (∀ (c : ℕ) (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerCSignedPhaseProd c θ x z) ⊆
        (c :: (x.active.qubits ++ z.active.qubits)).toFinset) →
  ∀ (φ : Angle) (X Y Z : Reg),
    LowGate.usedQubits (lower Pt L φ X Y Z) ⊆ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset

end AF
end PTP
end Shor
