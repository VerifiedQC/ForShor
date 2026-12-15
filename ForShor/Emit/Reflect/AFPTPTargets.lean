import ForShor.Emit.Reflect.AFSymbolic
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Statement
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed

/-!
# The ancilla-free PTP IR (`shave_ptp_ir`): templates of `PTP.AF.lower`

The PhaseTripleProduct counterpart of `Reflect/AFTargets.lean`. Extraction is by evaluation, as there.
`PTP.AF.lower` is `noncomputable` only because its point weights (`PTP.AF.weight`, a matrix inverse)
are. So the circuit is mirrored with the weight as a parameter (`lowerFuelW`). It is the circuit at
the real weights by `lowerFuel_eq_W` (proved), and the IR leaves the weight to the `coeff` oracle.

**Templates.**
* `shave_ptp_w<wx>_<wy>_<wz>_<flags>` (registers `x, y, z`, angle `phi`): one per visited call, as
  `PTP.AF.lowerFuel` makes it: a node (`nodeSteps`, point by point) or the leaf (`PTP.AF.leaf`).
* The leaf is translated op for op (`CNOT` and `CPhase`; multipliers with denominator 2 as `div2`).
* Ops of a node are translated as `PTP.AF.opLow`: `CNOT`, `Toffoli`, `CPhase`, `CCPhase`, and the PP
  children as calls into the PP templates of `AFIR.doc` at `L := ofPolicyShaved P` (`shave_product`,
  `shave_cproduct`, whose control is the overflow bit).
* A `child3` is a call to the child PTP template.

**Coefficients.** Point `l` of PTP band `j` is `coeff(phi, base + Σ_{i<j} (3kᵢ − 2) + l, W)`, where
`base` is the number of PP points (`Σ q kᵢ` over the PP policy's bands). The PP templates keep their
own indices `< base`, so one oracle serves both.

**Checked** (`Tests/ShavePTP.lean`). At small widths and an arbitrary weight oracle, the instantiated
entry agrees gate by gate with `lowerFuelW` at the same weights. Since the mirror is parametric, this
checks the extraction for every weight function, the real one included.
-/

namespace Shor
namespace PTP
namespace AF

open Operations Shor.AF

/-! ## The circuit with the weight as a parameter -/

/-- `nodeSteps` with the point weights `w`. -/
def nodeStepsW (w : ℕ → ℚ) (T : PTPTable) (W : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    List Step :=
  let Xl := Shor.AF.limbs X T.k W
  let Yl := Shor.AF.limbs Y T.k W
  let Zl := Shor.AF.limbs Z T.k W
  (List.range T.pts.length).flatMap fun l =>
    pointSteps (a * w l) (row T.k (T.pts.getD l (.int 0))) Xl Yl Zl
      (limbFlags T.k fx) (limbFlags T.k fy) (limbFlags T.k fz)

theorem nodeSteps_eq_W (T : PTPTable) (W : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    nodeSteps T W a X Y Z fx fy fz = nodeStepsW (weight T W) T W a X Y Z fx fy fz := rfl

/-- `lowerFuel` with the weights `wt T W l`. -/
def lowerFuelW (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (L : PhaseProductLowerer) :
    ℕ → Angle → Reg → Reg → Reg → Bool → Bool → Bool → LowGate
  | 0, a, X, Y, Z, fx, fy, fz => leaf a X Y Z fx fy fz
  | fuel + 1, a, X, Y, Z, fx, fy, fz =>
      match Pt.choose (max X.width (max Y.width Z.width)) with
      | none => leaf a X Y Z fx fy fz
      | some T =>
          let W := limbWidth3 ![X.width, Y.width, Z.width] T.k
          if W < 1 then leaf a X Y Z fx fy fz
          else
            LowGate.sequence ((nodeStepsW (wt T W) T W a X Y Z fx fy fz).map fun
              | .op o => opLow L o
              | .child3 θ X' Y' Z' gx gy gz => lowerFuelW wt Pt L fuel θ X' Y' Z' gx gy gz)

/-- At the real weights the mirror is the certified circuit. -/
theorem lowerFuel_eq_W (Pt : PTPPolicy) (L : PhaseProductLowerer) (fuel : ℕ) (a : Angle)
    (X Y Z : Reg) (fx fy fz : Bool) :
    lowerFuel Pt L fuel a X Y Z fx fy fz = lowerFuelW (fun T W l => weight T W l) Pt L fuel a X Y Z fx fy fz := by
  induction fuel generalizing a X Y Z fx fy fz with
  | zero => rfl
  | succ n ih =>
      simp only [lowerFuel, lowerFuelW]
      rcases Pt.choose (max X.width (max Y.width Z.width)) with _ | T
      · rfl
      · simp only
        split_ifs
        · rfl
        · rw [nodeSteps_eq_W]
          congr 1
          apply List.map_congr_left
          intro s _
          cases s with
          | op o => rfl
          | child3 θ X' Y' Z' gx gy gz => exact ih θ X' Y' Z' gx gy gz

/-- `lower` with the weights `wt`. -/
def lowerW (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (L : PhaseProductLowerer) (φ : Angle)
    (X Y Z : Reg) : LowGate :=
  lowerFuelW wt Pt L (X.width + Y.width + Z.width + 1) φ X Y Z true true true

theorem lower_eq_W (Pt : PTPPolicy) (L : PhaseProductLowerer) (φ : Angle) (X Y Z : Reg) :
    lower Pt L φ X Y Z = lowerW (fun T W l => weight T W l) Pt L φ X Y Z :=
  lowerFuel_eq_W Pt L _ φ X Y Z true true true

end AF
end PTP

namespace AFPTPIR

open IR Shor.AF Operations PTP PTP.AF

/-- A visited PTP call: widths and sign flags. -/
structure Sig3 where
  wx : ℕ
  wy : ℕ
  wz : ℕ
  fx : Bool
  fy : Bool
  fz : Bool
  deriving BEq, Repr, DecidableEq

def flagStr (b : Bool) : String := if b then "s" else "u"

def Sig3.name (s : Sig3) : String :=
  "shave_ptp_w" ++ toString s.wx ++ "_" ++ toString s.wy ++ "_" ++ toString s.wz ++ "_" ++
    flagStr s.fx ++ flagStr s.fy ++ flagStr s.fz

def canonX (s : Sig3) : Reg := Reg.interval 0 s.wx
def canonY (s : Sig3) : Reg := Reg.interval s.wx s.wy
def canonZ (s : Sig3) : Reg := Reg.interval (s.wx + s.wy) s.wz

/-- A qubit of the node. -/
def qref (X Y Z : Reg) (q : ℕ) : Except String RegExpr :=
  match X.qubits.findIdx? (· == q) with
  | some i => .ok (.qubit (.var "x") (.lit i))
  | none => match Y.qubits.findIdx? (· == q) with
    | some i => .ok (.qubit (.var "y") (.lit i))
    | none => match Z.qubits.findIdx? (· == q) with
      | some i => .ok (.qubit (.var "z") (.lit i))
      | none => .error s!"shave_ptp_ir: qubit {q} is outside the node's registers"

/-- An operand as a contiguous slice of one of the node's registers (an empty operand, a
one-bit limb's residue, is the empty slice of `x`). -/
def sliceRef (X Y Z : Reg) (S : Reg) : Except String RegExpr :=
  if S.qubits.isEmpty then .ok (.activeSlice (.var "x") (.lit 0) (.lit 0)) else
  let tryIn (nm : String) (r : Reg) : Option RegExpr :=
    match S.qubits.head? with
    | none => none
    | some q0 => match r.qubits.findIdx? (· == q0) with
      | none => none
      | some lo =>
          if (r.qubits.drop lo).take S.qubits.length == S.qubits then
            some (.activeSlice (.var nm) (.lit lo) (.lit (lo + S.qubits.length)))
          else none
  match tryIn "x" X with
  | some e => .ok e
  | none => match tryIn "y" Y with
    | some e => .ok e
    | none => match tryIn "z" Z with
      | some e => .ok e
      | none => .error "shave_ptp_ir: an operand is not a contiguous slice of the node's registers"

/-- `cE · t` for a multiplier `t` whose denominator is a power of two (at most `2^16`). -/
def scaleA (cE : AExpr) (t : ℚ) : Except String AExpr :=
  match (List.range 17).find? (fun e => t.den == 2 ^ e) with
  | none => .error s!"shave_ptp_ir: angle multiplier {t} has a non-dyadic denominator"
  | some e => do
      let base ← AFIR.scaleA cE ((t.num : ℚ))
      pure ((List.range e).foldl (fun a _ => AExpr.div2 a) base)

/-- The leaf template body (`PTP.AF.leaf` op for op, at angle `phi`). -/
def leafBody (s : Sig3) : Except String Node := do
  let X := canonX s
  let Y := canonY s
  let Z := canonZ s
  let wx := wts X.width s.fx
  let wy := wts Y.width s.fy
  let wz := wts Z.width s.fz
  let sx : ℚ := (wx.sum : ℤ)
  let sy : ℚ := (wy.sum : ℤ)
  let phi : AExpr := .var "phi"
  let cph (a b : ℕ) (t : ℚ) : Except String Node := do
    pure (.op "CPhase" [← qref X Y Z a, ← qref X Y Z b] [] (some (← scaleA phi t)) [])
  let cnot (a b : ℕ) : Except String Node := do
    pure (.op "CNOT" [← qref X Y Z a, ← qref X Y Z b] [] none [])
  let mut out : Array Node := #[]
  for i in List.range X.width do
    for j in List.range Y.width do
      let t : ℚ := (wx.getD i 0 : ℚ) * (wy.getD j 0 : ℚ)
      out := out.push (← cnot (qAt X.qubits i) (qAt Y.qubits j))
      for d in List.range Z.width do
        out := out.push (← cph (qAt Y.qubits j) (qAt Z.qubits d) (-t * (wz.getD d 0 : ℚ) / 2))
      out := out.push (← cnot (qAt X.qubits i) (qAt Y.qubits j))
  for i in List.range X.width do
    for d in List.range Z.width do
      out := out.push (← cph (qAt X.qubits i) (qAt Z.qubits d)
        ((wx.getD i 0 : ℚ) * (wz.getD d 0 : ℚ) * sy / 2))
  for j in List.range Y.width do
    for d in List.range Z.width do
      out := out.push (← cph (qAt Y.qubits j) (qAt Z.qubits d)
        ((wy.getD j 0 : ℚ) * (wz.getD d 0 : ℚ) * sx / 2))
  pure (.seq out.toList)

/-- One step of a node, with the PTP and PP signatures it calls. -/
def stepNode (X Y Z : Reg) (cE : AExpr) :
    Step → Except String (Node × List Sig3 × List AFIR.Sig)
  | .op (.cnot c t) => do
      pure (.op "CNOT" [← qref X Y Z c, ← qref X Y Z t] [] none [], [], [])
  | .op (.tof a b t) => do
      pure (.op "Toffoli" [← qref X Y Z a, ← qref X Y Z b, ← qref X Y Z t] [] none [], [], [])
  | .op (.tap θ a b) => do
      pure (.op "CPhase" [← qref X Y Z a, ← qref X Y Z b] [] (some (← scaleA cE θ)) [], [], [])
  | .op (.ctap θ c a b) => do
      pure (.op "CCPhase" [← qref X Y Z c, ← qref X Y Z a, ← qref X Y Z b] []
        (some (← scaleA cE θ)) [], [], [])
  | .op (.child _ θ A B) => do
      let s : AFIR.Sig := ⟨false, A.qubits.length, B.qubits.length⟩
      pure (.call "shave_product" [.lit s.wx, .lit s.wz] [← scaleA cE θ]
        [← sliceRef X Y Z A, ← sliceRef X Y Z B], [], [s])
  | .op (.cchild _ c θ A B) => do
      let s : AFIR.Sig := ⟨true, A.qubits.length, B.qubits.length⟩
      pure (.call "shave_cproduct" [.lit s.wx, .lit s.wz] [← scaleA cE θ]
        [← qref X Y Z c, ← sliceRef X Y Z A, ← sliceRef X Y Z B], [], [s])
  | .child3 θ A B C gx gy gz => do
      let s : Sig3 := ⟨A.qubits.length, B.qubits.length, C.qubits.length, gx, gy, gz⟩
      pure (.call s.name [] [← scaleA cE θ]
        [← sliceRef X Y Z A, ← sliceRef X Y Z B, ← sliceRef X Y Z C], [s], [])

/-- The PTP band offset at width `n`, after `base` PP points. -/
def bandOffset (Pt : PTPPolicy) (base n : ℕ) : ℕ :=
  base + ((Pt.bands.take (Pt.bands.findIdx fun b => decide (b.threshold ≤ n))).map
    fun b => pointCount b.table.k).sum

/-- The body of a PTP signature (`lowerFuel`'s step at that call). The fuel is never short at the
canonical widths: every level narrows every operand. -/
def bodyOf (Pt : PTPPolicy) (base : ℕ) (s : Sig3) :
    Except String (Node × List Sig3 × List AFIR.Sig) := do
  let X := canonX s
  let Y := canonY s
  let Z := canonZ s
  let n := max X.width (max Y.width Z.width)
  match Pt.choose n with
  | none => pure (← leafBody s, [], [])
  | some T =>
      let W := limbWidth3 ![X.width, Y.width, Z.width] T.k
      if W < 1 then pure (← leafBody s, [], [])
      else
        let off := bandOffset Pt base n
        let Xl := Shor.AF.limbs X T.k W
        let Yl := Shor.AF.limbs Y T.k W
        let Zl := Shor.AF.limbs Z T.k W
        let mut nodes : Array Node := #[]
        let mut s3 : Array Sig3 := #[]
        let mut s2 : Array AFIR.Sig := #[]
        for l in List.range T.pts.length do
          let cE := AExpr.coeff (.var "phi") (off + l) (.lit W)
          for st in pointSteps 1 (row T.k (T.pts.getD l (.int 0))) Xl Yl Zl
              (limbFlags T.k s.fx) (limbFlags T.k s.fy) (limbFlags T.k s.fz) do
            let (nd, a, b) ← stepNode X Y Z cE st
            nodes := nodes.push nd
            s3 := s3 ++ a.toArray
            s2 := s2 ++ b.toArray
        pure (.seq nodes.toList, s3.toList, s2.toList)

def templateOf (s : Sig3) (bd : Node) : Template :=
  { name := s.name, wParams := [], aParams := ["phi"], rParams := ["x", "y", "z"], body := bd
    provenance := "Shor.PTP.AF.lowerFuel" }

/-- Every PTP signature reachable from `todo` (parents first), and the PP calls they make. -/
def collect (Pt : PTPPolicy) (base : ℕ) :
    ℕ → List Sig3 → List Sig3 → List Template → List AFIR.Sig →
      Except String (List Template × List AFIR.Sig)
  | _, [], _, acc, pp => .ok (acc.reverse, pp)
  | 0, _ :: _, _, _, _ => .error "shave_ptp_ir: extraction fuel exhausted"
  | fuel + 1, s :: rest, seen, acc, pp =>
      if seen.contains s then collect Pt base fuel rest seen acc pp
      else do
        let (bd, kids, pps) ← bodyOf Pt base s
        collect Pt base fuel (rest ++ kids) (s :: seen) (templateOf s bd :: acc)
          (pp ++ pps.filter (fun p => !pp.contains p))

/-- The PP points before the PTP ones. -/
def ppBase (P : ShorLoweringPolicy) : ℕ := (P.bands.map fun b => q b.table.k).sum

/-- The entry: the top call `(wx, wy, wz)`, signed operands. -/
def entry (sigs : List Sig3) : Template :=
  let key : WExpr := .add (.add (.mul (.var "xw") (.lit (2 ^ 48))) (.mul (.var "yw") (.lit (2 ^ 24))))
    (.var "zw")
  { name := "shave_ptp", wParams := ["xw", "yw", "zw"], aParams := ["phi"], rParams := ["x", "y", "z"]
    body := (sigs.filter (fun s => s.fx && s.fy && s.fz)).foldr
      (fun s rest => .cond (.eq key (.lit (s.wx * 2 ^ 48 + s.wy * 2 ^ 24 + s.wz)))
        (.call s.name [] [.var "phi"] [.var "x", .var "y", .var "z"]) rest)
      (.call "shave_width_not_extracted" [] [] [])
    provenance := "Shor.PTP.AF.lower" }

/-- **The `shave_ptp_ir` document** of `Pt` at the top calls `roots`, its PP children lowered by
`ofPolicyShaved P`: the PTP entry and templates, then the symbolic PP document (`AFSym.doc`). -/
def doc (P : ShorLoweringPolicy) (Pt : PTPPolicy) (roots : List (ℕ × ℕ × ℕ)) (fuel : ℕ := 100000) :
    Except String Doc := do
  let todo : List Sig3 := roots.map fun r => ⟨r.1, r.2.1, r.2.2, true, true, true⟩
  let (ts, _) ← collect Pt (ppBase P) fuel todo [] [] []
  let ppDoc := AFSym.doc P
  pure { templates := entry todo :: ts ++ ppDoc.templates
         opaqueFns := ppDoc.opaqueFns
         entry := "shave_ptp" }

/-- The `coeff` oracle: the PP policy's points, then `ptpW T W l` for the PTP bands. -/
def coeffWith (P : ShorLoweringPolicy) (Pt : PTPPolicy) (ptpW : PTPTable → ℕ → ℕ → ℚ) :
    ℕ → ℕ → Option ℚ := fun g mv =>
  if g < ppBase P then AFIR.coeffDispatch P g mv
  else
    let rec go : List PTPBand → ℕ → Option ℚ
      | [], _ => none
      | b :: bs, l => if l < pointCount b.table.k then some (ptpW b.table mv l) else go bs (l - pointCount b.table.k)
    go Pt.bands (g - ppBase P)

/-- The entry instantiated at the canonical registers of `(wx, wy, wz)`. -/
def instantiateAt (P : ShorLoweringPolicy) (Pt : PTPPolicy) (ptpW : PTPTable → ℕ → ℕ → ℚ) (d : Doc)
    (wx wy wz : ℕ) (phi : Angle) (fuel : ℕ := 4096) : Except String LowGate :=
  let s : Sig3 := ⟨wx, wy, wz, true, true, true⟩
  IR.instantiate d "shave_ptp"
    { w := fun n => if n == "xw" then some wx else if n == "yw" then some wy
        else if n == "zw" then some wz else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n => if n == "x" then some (ExtReg.ofReg (canonX s))
        else if n == "y" then some (ExtReg.ofReg (canonY s))
        else if n == "z" then some (ExtReg.ofReg (canonZ s)) else none
      opaqueW := AFSym.opaqueFn
      coeff := coeffWith P Pt ptpW } fuel

/-- The mirror circuit at the same weights and registers. -/
def realAt (P : ShorLoweringPolicy) (Pt : PTPPolicy) (ptpW : PTPTable → ℕ → ℕ → ℚ) (wx wy wz : ℕ)
    (phi : Angle) : LowGate :=
  let s : Sig3 := ⟨wx, wy, wz, true, true, true⟩
  lowerW ptpW Pt (PhaseProductLowerer.ofPolicyShaved P) phi (canonX s) (canonY s) (canonZ s)

open Lean (Json toJson) in
/-- The `shave_ptp_ir` key and its convention, for the PTP document. -/
def shaveJson (P : ShorLoweringPolicy) (Pt : PTPPolicy) (certificate : String) (n : ℕ) :
    Except String (List (String × Json)) := do
  let d ← doc P Pt [(n, n, n)]
  pure [("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str certificate),
    ("pp_lowerer", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy"),
    ("coeff_convention", Json.str "coeff(phi, g, W): g < pp_points indexes the PP policy's concatenated points (Cramer weights); g ≥ pp_points indexes the PTP bands' concatenated points (PTP.AF.weight); W the node's limb width"),
    ("pp_points", toJson (ppBase P)),
    ("shave_ptp_ir", IR.docJson d)]

end AFPTPIR
end Shor
