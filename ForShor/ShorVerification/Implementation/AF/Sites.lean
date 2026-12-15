import ForShor.ShorVerification.Implementation.AF.Node
import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.QFT.Proofs.Macros

/-!
# Ancilla-free consumer sites: `PhaseProdUsingAF`, square+strip, the AF QFT (J5, P-AF7)

Parallel consumers of the ancilla-free phase product (BUILD_SCOPE §2 J5, A §4). Nothing upstream
changes: `Gate.PhaseProdUsing`, `Balanced.defaultPlan` and the QFT plan keep their definitions and
theorems; the AF sites sit beside them.

* **`Gate.PhaseProdUsingAF φ x z`** (A §4, A11): the *unsigned* product `exp(iπφ·val(x)·val(z))` on the
  **unextended** registers, as the compensation taps of the S convention followed by
  `SignedPhaseProd φ x z` (`val_u(R) = ⟦R⟧ + 2^m·top(R)`): `(w_x − 1) + (w_z − 1)` taps, no
  `zeroExtend`, no workspace. It is `AF.callChild` on two unsigned registers. `CPhaseProdUsingAF`
  is the controlled form (controlled taps, `CSignedPhaseProd`).
* **Square+strip** (A §4, oracle `rect.py`, A12): `φ·x·z = Σ_b φ·2^{b·w_z}·x_b·z` with the longer
  operand cut into blocks of the shorter one's width (lower blocks unsigned, the top block keeps the
  operand's sign), recursing while the width ratio exceeds `ρ`; each leaf product is an AF child call
  on native widths, with no padding. `AF.stripOps`, the gates `AF.stripGate` (signed, replaces
  `SignedPhaseProd`) and `AF.stripUsingGate` (unsigned, replaces `PhaseProdUsing`), the width-only
  shape `AF.stripShape`, and the pass `AF.balanceAF ρ` (every signed site → its strip gate, beside
  `Balanced.balanceU`).
* **Unextension** `AF.unextendBy`: every `PhaseProdUsing`/`CPhaseProdUsing` macro occurrence of a gate
  (recognised structurally, operands checked equal) is replaced by an AF site; `AF.unextend` uses
  `PhaseProdUsingAF`, `AF.fullBoardAF ρ` the strip sites (the full board's J5 configuration).
* **The AF QFT** `AF.lowerQFTAF L r`: the QFT recursion of `lowerQFTPlan` with every twiddle product
  an AF site lowered by `L`: no workspace.

The claims are `Prop` definitions at the end (`thm:unsignedViaSigned`, `thm:strip`, the pass and
QFT statements); the peak statements are in `QubitCount/Proofs/ModMulAFL.lean`.
-/

namespace Shor

open Operations

/-! ## Lowering an op list through a lowerer -/

namespace AF

/-- The low-level gate of an op, as the compiler (`PhaseProductLowerer.lowerGate`) lowers its gate:
adders as they are, every phase product (taps included) through `L`. (`PTP.AF.opLow` lowers taps
by the naive leaf instead; the two agree wherever `L`'s plan at one-bit operands is the leaf.) -/
def opLow (L : PhaseProductLowerer) : Op → LowGate
  | .cnot c t => LowGate.CNOT c t
  | .tof a b t => LowGate.Toffoli a b t
  | .tap θ a b => L.lowerSignedPhaseProd θ (bitReg a) (bitReg b)
  | .ctap θ c a b => L.lowerCSignedPhaseProd c θ (bitReg a) (bitReg b)
  | .child _ θ X Z => L.lowerSignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
  | .cchild _ c θ X Z => L.lowerCSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)

/-- An op list lowered through `L`. -/
def lowerOps (L : PhaseProductLowerer) (ops : List Op) : LowGate :=
  LowGate.sequence (ops.map (opLow L))

end AF

/-! ## The unsigned site -/

namespace Gate

/-- **The ancilla-free unsigned phase product** on unextended registers: compensation taps, then
the signed product. -/
def PhaseProdUsingAF (phi : Angle) (x z : Reg) : Gate :=
  AF.opsGate (AF.callChild 0 none phi x z false false)

/-- The controlled form. -/
def CPhaseProdUsingAF (ctrl : ℕ) (phi : Angle) (x z : Reg) : Gate :=
  AF.opsGate (AF.callChild 0 (some ctrl) phi x z false false)

end Gate

namespace AF

/-- `PhaseProdUsingAF` lowered through `L`. -/
def lowerPhaseProdUsingAF (L : PhaseProductLowerer) (phi : Angle) (x z : Reg) : LowGate :=
  lowerOps L (callChild 0 none phi x z false false)

/-- `CPhaseProdUsingAF` lowered through `L`. -/
def lowerCPhaseProdUsingAF (L : PhaseProductLowerer) (ctrl : ℕ) (phi : Angle) (x z : Reg) : LowGate :=
  lowerOps L (callChild 0 (some ctrl) phi x z false false)

/-! ## Square+strip -/

/-- The square+strip program with fuel (`oracle/rect.py`): the longer operand first; equal-enough
widths (`w_x ≤ ρ·w_z`) are one AF child call; otherwise blocks of the shorter width, the block `b`
at angle `a · 2^{b·w_z}`, the top block keeping the sign flag. -/
def stripOpsFuel (rho : ℚ) (ctrl : Option ℕ) : ℕ → Angle → Reg → Reg → Bool → Bool → List Op
  | 0, a, X, Z, sx, sz => callChild 0 ctrl a X Z sx sz
  | fuel + 1, a, X₀, Z₀, sx₀, sz₀ =>
      let sw := decide (X₀.width < Z₀.width)
      let X := if sw then Z₀ else X₀
      let Z := if sw then X₀ else Z₀
      let sx := if sw then sz₀ else sx₀
      let sz := if sw then sx₀ else sz₀
      if Z.width = 0 then []
      else if (X.width : ℚ) ≤ rho * (Z.width : ℚ) then callChild 0 ctrl a X Z sx sz
      else
        let w := Z.width
        let B := (X.width + w - 1) / w
        (List.range B).flatMap fun b =>
          let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
          stripOpsFuel rho ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz

/-- The square+strip program (fuel `w_x + w_z + 1`: every block call shrinks `w_x + w_z`). -/
def stripOps (rho : ℚ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Op :=
  stripOpsFuel rho ctrl (X.width + Z.width + 1) a X Z sx sz

/-- The width-only shape of the square+strip program: its leaf products `(w_x, w_z, s_x, s_z)` in
order (`AF.Rec`-style, for kernel numerals). -/
def stripShapeFuel (rho : ℚ) : ℕ → ℕ → ℕ → Bool → Bool → List (ℕ × ℕ × Bool × Bool)
  | 0, wx, wz, sx, sz => [(wx, wz, sx, sz)]
  | fuel + 1, wx₀, wz₀, sx₀, sz₀ =>
      let sw := decide (wx₀ < wz₀)
      let wx := if sw then wz₀ else wx₀
      let wz := if sw then wx₀ else wz₀
      let sx := if sw then sz₀ else sx₀
      let sz := if sw then sx₀ else sz₀
      if wz = 0 then []
      else if (wx : ℚ) ≤ rho * (wz : ℚ) then [(wx, wz, sx, sz)]
      else
        let B := (wx + wz - 1) / wz
        (List.range B).flatMap fun b =>
          let w := if b + 1 < B then wz else wx - (B - 1) * wz
          stripShapeFuel rho fuel w wz (sx && decide (b + 1 = B)) sz

/-- The leaf products of the square+strip program on `w_x × w_z` operands. -/
def stripShape (rho : ℚ) (wx wz : ℕ) (sx sz : Bool) : List (ℕ × ℕ × Bool × Bool) :=
  stripShapeFuel rho (wx + wz + 1) wx wz sx sz

/-- The square+strip replacement of `SignedPhaseProd φ x z` (signed operands). -/
def stripGate (rho : ℚ) (phi : Angle) (x z : ExtReg) : Gate :=
  opsGate (stripOps rho none phi x.active z.active true true)

/-- The square+strip replacement of `CSignedPhaseProd ctrl φ x z`. -/
def cStripGate (rho : ℚ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : Gate :=
  opsGate (stripOps rho (some ctrl) phi x.active z.active true true)

/-- The square+strip unsigned site (replaces `PhaseProdUsing φ x z ws`; J5). At `w_x ≤ ρ·w_z` (either
order) it is `PhaseProdUsingAF`. -/
def stripUsingGate (rho : ℚ) (phi : Angle) (x z : Reg) : Gate :=
  opsGate (stripOps rho none phi x z false false)

/-- The controlled square+strip unsigned site. -/
def cStripUsingGate (rho : ℚ) (ctrl : ℕ) (phi : Angle) (x z : Reg) : Gate :=
  opsGate (stripOps rho (some ctrl) phi x z false false)

/-- The ancilla-free balancing pass (beside `Balanced.balanceU`): every signed and controlled signed
phase-product site becomes its square+strip gate; everything else is unchanged. -/
def balanceAF (rho : ℚ) : Gate → Gate
  | .seq U V => .seq (balanceAF rho U) (balanceAF rho V)
  | .adj U => .adj (balanceAF rho U)
  | .SignedPhaseProd φ x z => stripGate rho φ x z
  | .CSignedPhaseProd q φ x z => cStripGate rho q φ x z
  | G => G

/-! ## Unextension: the macro sites replaced -/

/-- Recognise one `PhaseProdUsing` / `CPhaseProdUsing` macro occurrence (`zeroExtend x 1 ;;
zeroExtend z 1 ;; (C)SignedPhaseProd φ (x.grow 1) (z.grow 1) ;; zeroDealloc z 1 ;; zeroDealloc x 1`,
operands checked equal) and give its AF replacement. -/
def macroSite? (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) :
    Gate → Option Gate
  | .seq (.zeroExtend xe n₁) (.seq (.zeroExtend ze n₂)
      (.seq core (.seq (.zeroDealloc ze' n₃) (.zeroDealloc xe' n₄)))) =>
      if n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 ∧ n₄ = 1 ∧ ze' = ze ∧ xe' = xe then
        match core with
        | .SignedPhaseProd φ xg zg =>
            if xg = xe.grow 1 ∧ zg = ze.grow 1 then some (f φ xe.active ze.active) else none
        | .CSignedPhaseProd c φ xg zg =>
            if xg = xe.grow 1 ∧ zg = ze.grow 1 then some (cf c φ xe.active ze.active) else none
        | _ => none
      else none
  | _ => none

/-- Replace every macro occurrence of a gate by an AF site (the rest unchanged). -/
def unextendBy (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) : Gate → Gate
  | .seq U V =>
      match macroSite? f cf (.seq U V) with
      | some g => g
      | none => .seq (unextendBy f cf U) (unextendBy f cf V)
  | .adj U => .adj (unextendBy f cf U)
  | G => G

/-- Every macro site as `PhaseProdUsingAF` / `CPhaseProdUsingAF`. -/
def unextend : Gate → Gate := unextendBy Gate.PhaseProdUsingAF Gate.CPhaseProdUsingAF

/-- The full board's J5 configuration: every macro site as its unsigned square+strip site. -/
def fullBoardAF (rho : ℚ) : Gate → Gate := unextendBy (stripUsingGate rho) (cStripUsingGate rho)

/-! ## The ancilla-free QFT -/

/-- The QFT recursion of `lowerQFTPlan` with each twiddle product `PhaseProdUsingAF` lowered by `L`:
no workspace register. -/
def lowerQFTAF (L : PhaseProductLowerer) (r : Reg) : LowGate :=
  if h0 : regSize r = 0 then LowGate.id
  else if h1 : regSize r = 1 then LowGate.H (r.lowQubit (by omega))
  else
    lowerQFTAF L (rightReg r) ;;
      lowerPhaseProdUsingAF L (qftPhi (regSize r)) (leftReg r) (rightReg r) ;;
      lowerQFTAF L (leftReg r) ;;
      LowGate.RadixReverse r (regSize r / 2)
termination_by regSize r
decreasing_by
  · have hhalfPos : 0 < regSize r / 2 := Nat.div_pos (by omega) (by decide)
    rw [regSize_rightReg]
    exact Nat.sub_lt (by omega) hhalfPos
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-! ## Statements (P-AF7) -/

/-- Every phase-product site of a gate has disjoint operands (and its control outside both). -/
def SitesDisjoint : Gate → Prop
  | .seq U V => SitesDisjoint U ∧ SitesDisjoint V
  | .adj U => SitesDisjoint U
  | .SignedPhaseProd _ x z => ExtReg.OwnedDisjoint x z
  | .CSignedPhaseProd c _ x z => ExtReg.OwnedDisjoint x z ∧ ExtReg.CtrlDisjoint c x z
  | _ => True

/-- **Statement (`thm:unsignedViaSigned`, A11).** On two disjoint registers the AF unsigned site
puts the phase `exp(iπφ·val(x)·val(z))` on **every** basis ket (no workspace, no cleanliness). -/
def PhaseProdUsingAFKetStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : Prop :=
  ∀ (phi : Angle) (x z : Reg), Disjoint x z → ∀ b : qs.Basis,
    qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b) =
      Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
        ((RegEncoding.toNat x b : ℂ) * (RegEncoding.toNat z b : ℂ))) • qs.ket b

/-- **Statement.** The controlled twin (control outside both registers). -/
def CPhaseProdUsingAFKetStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    Prop :=
  ∀ (ctrl : ℕ) (phi : Angle) (x z : Reg), Disjoint x z → ctrl ∉ x.qubits → ctrl ∉ z.qubits →
    ∀ b : qs.Basis,
      qs.eval (Gate.CPhaseProdUsingAF ctrl phi x z) (qs.ket b) =
        (if RegEncoding.bit ctrl b then
          Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
            ((RegEncoding.toNat x b : ℂ) * (RegEncoding.toNat z b : ℂ)))
        else 1) • qs.ket b

/-- **Statement.** The AF site agrees with the upstream macro wherever the macro's workspace is
clean (so every upstream use of `eval_PhaseProdUsing_ket` transfers). -/
def PhaseProdUsingAFAgreesStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    Prop :=
  ∀ (phi : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) (b : qs.Basis), ws.Clean b →
    qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b) = qs.eval (Gate.PhaseProdUsing phi x z ws) (qs.ket b)

/-- **Statement (`thm:strip`, A12).** For `ρ ≥ 1` the square+strip gate is the signed product on
every state, for disjoint operands. -/
def StripStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) : Prop :=
  1 ≤ rho → ∀ (phi : Angle) (x z : ExtReg), ExtReg.OwnedDisjoint x z → ∀ ψ : qs.State,
    qs.eval (stripGate rho phi x z) ψ = qs.eval (Gate.SignedPhaseProd phi x z) ψ

/-- **Statement.** The controlled twin. -/
def CStripStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) : Prop :=
  1 ≤ rho → ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), ExtReg.OwnedDisjoint x z →
    ExtReg.CtrlDisjoint ctrl x z → ∀ ψ : qs.State,
      qs.eval (cStripGate rho ctrl phi x z) ψ = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ

/-- **Statement.** The unsigned square+strip site is `PhaseProdUsingAF` on every state. -/
def StripUsingStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) : Prop :=
  1 ≤ rho → ∀ (phi : Angle) (x z : Reg), Disjoint x z → ∀ ψ : qs.State,
    qs.eval (stripUsingGate rho phi x z) ψ = qs.eval (Gate.PhaseProdUsingAF phi x z) ψ

/-- **Statement.** The controlled twin. -/
def CStripUsingStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) :
    Prop :=
  1 ≤ rho → ∀ (ctrl : ℕ) (phi : Angle) (x z : Reg), Disjoint x z → ctrl ∉ x.qubits →
    ctrl ∉ z.qubits → ∀ ψ : qs.State,
      qs.eval (cStripUsingGate rho ctrl phi x z) ψ = qs.eval (Gate.CPhaseProdUsingAF ctrl phi x z) ψ

/-- **Statement.** The AF balancing pass keeps the semantics of every gate whose sites are
disjoint. -/
def BalanceAFCorrectStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) :
    Prop :=
  1 ≤ rho → ∀ G : Gate, SitesDisjoint G → ∀ ψ : qs.State, qs.eval (balanceAF rho G) ψ = qs.eval G ψ

/-- **Statement.** Unextension replaces exactly the macro: `unextend (PhaseProdUsing φ x z ws) =
PhaseProdUsingAF φ x z`, and the same for the controlled macro and for `fullBoardAF`. -/
def UnextendMacroStmt : Prop :=
  ∀ (rho : ℚ) (ctrl : ℕ) (phi : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z),
    unextend (Gate.PhaseProdUsing phi x z ws) = Gate.PhaseProdUsingAF phi x z ∧
    unextend (Gate.CPhaseProdUsing ctrl phi x z ws) = Gate.CPhaseProdUsingAF ctrl phi x z ∧
    fullBoardAF rho (Gate.PhaseProdUsing phi x z ws) = stripUsingGate rho phi x z ∧
    fullBoardAF rho (Gate.CPhaseProdUsing ctrl phi x z ws) = cStripUsingGate rho ctrl phi x z

/-- **Statement (AF QFT correctness).** Through an admissible ancilla-free lowerer the AF QFT is the
QFT on every state of a register with no reserve. -/
def LowerQFTAFCorrectStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) : Prop :=
  L.need = zeroNeed → L.policy.Admissible → ∀ (r : Reg) (ψ : qs.State),
    LowerGateClass.evalL (qs := qs) (lowerQFTAF L r) ψ = qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ

/-- **Statement (AF QFT qubits).** If `L`'s products touch only their operands, the AF QFT touches only
its register. -/
def QFTAFQubitsStmt (L : PhaseProductLowerer) : Prop :=
  (∀ (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerSignedPhaseProd θ x z) ⊆
        (x.active.qubits ++ z.active.qubits).toFinset) →
  ∀ r : Reg, LowGate.usedQubits (lowerQFTAF L r) ⊆ r.qubits.toFinset

end AF

end Shor
