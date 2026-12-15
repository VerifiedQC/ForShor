import ForShor.Emit.Reflect.AFPTPTargets
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel

/-!
# The census of the ancilla-free PTP document (`shave_census`), and the document's keys

The PhaseTripleProduct `.shave` document had `shave_ptp_ir` and its convention, but no schema, no lowerer and no
per-root count. This module adds them, as the PhaseProduct `forshor.shave/v2` document has.

* `docCount3 P d s`: the **structural count** of the call `s` in the printed IR.
  - Every `shave_ptp_w*` template is counted from its ops, children first: `CNOT`, `Toffoli`, `CPhase` and `CCPhase`
    at `AF.Rec.tapCost`.
  - A call into the PP dispatchers (`shave_product`, `shave_cproduct` at literal widths) counts as `AF.Rec.census` /
    `cCensus` of `ofPolicyShaved P` (P-AF5's census, proved equal to the lowered circuit's resources).
* `census3 P Pt s`: the same count taken **from the circuit generator**, not from the IR. It walks
  the widths of `PTP.AF.nodeStepsW`, counting the leaf grids and repeated departures without constructing
  gates or angle lists. PP and PTP children are memoised on the call.
* `shaveJson3`: the keys the `.shave` PTP document carries.
  - `schema` = `forshor.shave/v2`, `lowerer` = `Shor.PTP.AF.lower` (the PP document has the same schema and
    `ofPolicyShaved` as its lowerer); `policy_schema` keeps the policy part's own schema.
  - `shave_census`: one row per root, the structural count, and `census_agrees` = (structural count = `census3`).
  - `submitted_overflow`, `certificate`, `pp_lowerer`, `coeff_convention`, `pp_points`, `shave_ptp_ir`, as before.

**Checked** (`Tests/ShavePTPCensus.lean`, small widths, an arbitrary weight oracle): the structural count, `census3`
and `LowGate.resources` of the instantiated entry and of the real circuit (`PTP.AF.lowerW`) are equal.
`PTPCensusStmt` (all widths, real weights) is a statement only.
-/

namespace Shor
namespace AFPTPIR

open IR Shor.AF Operations PTP PTP.AF

/-- Memo tables of the two counts. -/
structure Memo where
  ptp : List (Sig3 × GateResources) := []
  pp : List (AFIR.Sig × GateResources) := []

/-- The census of a PP child, memoised. -/
def ppCount (P : ShorLoweringPolicy) (s : AFIR.Sig) : StateM Memo GateResources := do
  match (← get).pp.lookup s with
  | some r => pure r
  | none =>
      let r := AFIR.censusOf P s
      modify fun m => { m with pp := (s, r) :: m.pp }
      pure r

/-! ## The structural count of the printed IR -/

/-- The count of one node of a PTP template, the child PTP templates' counts in `tbl`. -/
def nodeCount3 (P : ShorLoweringPolicy) (tbl : List (String × GateResources)) :
    Node → StateT Memo (Except String) GateResources
  | .op name rs ns a fl => liftE (AFIR.nodeCount [] (.op name rs ns a fl))
  | .seq bs => bs.foldlM (fun acc n => return GateResources.seq acc (← nodeCount3 P tbl n)) {}
  | .call "shave_product" [.lit a, .lit b] _ _ => fun m =>
      let (r, m') := (ppCount P ⟨false, a, b⟩).run m
      .ok (r, m')
  | .call "shave_cproduct" [.lit a, .lit b] _ _ => fun m =>
      let (r, m') := (ppCount P ⟨true, a, b⟩).run m
      .ok (r, m')
  | .call name [] _ _ => match tbl.lookup name with
    | some r => pure r
    | none => liftE (Except.error s!"shave_ptp_ir count: {name} not counted yet")
  | _ => liftE (Except.error "shave_ptp_ir count: unexpected node")
where
  liftE {α : Type} (e : Except String α) : StateT Memo (Except String) α := fun m => e.map (·, m)

/-- The count of every `shave_ptp_w*` template, children first. -/
def templateCounts3 (P : ShorLoweringPolicy) (d : Doc) :
    StateT Memo (Except String) (List (String × GateResources)) :=
  (d.templates.filter (fun t => t.name.startsWith "shave_ptp_w")).reverse.foldlM
    (fun tbl t => return (t.name, ← nodeCount3 P tbl t.body) :: tbl) []

/-- **The structural count** of the call `s` in the printed IR. -/
def docCount3 (P : ShorLoweringPolicy) (d : Doc) (s : Sig3) : Except String GateResources := do
  let (tbl, _) ← (templateCounts3 P d).run {}
  match tbl.lookup s.name with
  | some r => pure r
  | none => .error s!"shave_ptp_ir count: {s.name} not in the document"

/-! ## The count from the circuit generator -/

/-- `PTP.AF.leaf`: two CNOTs per pair, a phase grid per pair and two marginal grids.
Sign flags affect the angles only. No gates are elided, even for a zero angle. -/
def leafCost (s : Sig3) : GateResources :=
  let pairs := s.wx * s.wy
  GateResources.seq { cnot := 2 * pairs } (Rec.leaf false (pairs + s.wx + s.wy) s.wz)

/-- The resources of one AF op of a PTP node (`PTP.AF.opLow` at `ofPolicyShaved P`). -/
def opCost (P : ShorLoweringPolicy) : Shor.AF.Op → StateM Memo GateResources
  | .cnot _ _ => pure { cnot := 1 }
  | .tof _ _ _ => pure { toffoli := 1 }
  | .tap _ _ _ => pure (Rec.tapCost false)
  | .ctap _ _ _ _ => pure (Rec.tapCost true)
  | .child _ _ A B => ppCount P ⟨false, A.qubits.length, B.qubits.length⟩
  | .cchild _ _ _ A B => ppCount P ⟨true, A.qubits.length, B.qubits.length⟩

/-- The controlled `callChild` at the end of each slice. Both residues are unsigned. -/
private def sliceChild (P : ShorLoweringPolicy) (a b : ℕ) : StateM Memo GateResources := do
  if a = 0 ∨ b = 0 then return {}
  let child ← ppCount P ⟨true, a, b⟩
  return Rec.callChildCost true (fun _ _ => child) (max a b + 1) a b false false

/-- `pointSteps` on widths. Each static bit and each adder produces one slice. X departs
against two rows, Y against a register and a row, Z against two registers. The same
adder cost counts departure and return; the final triple-product child occurs once. -/
private def pointCount3 (P : ShorLoweringPolicy) (child : Sig3 → StateM Memo GateResources)
    (xs ys zs : List ℕ) (gx gy gz : List Bool) (r : List ℤ) : StateM Memo GateResources := do
  if let [j] := support r then
    return ← child ⟨xs.getD j 0, ys.getD j 0, zs.getD j 0, gx.getD j false, gy.getD j false, gz.getD j false⟩
  let some px := planRow r gx | return {}
  let some py := planRow r gy | return {}
  let some pz := planRow r gz | return {}
  let side (ws : List ℕ) (flags : List Bool) (p : RowPlan) :=
    let (bits, widths) := Rec.sideShape ws flags p
    (ws.getD p.d 0 - 1, bits + widths.length,
      widths.foldl (fun acc w => GateResources.seq acc (Rec.adderCost w)) {})
  let (x, nx, ax) := side xs gx px
  let (y, ny, ay) := side ys gy py
  let (z, nz, az) := side zs gz pz
  let partners := ((support r).map fun j => zs.getD j 0).sum
  let taps := Rec.scale (nx * (ny * partners + nz * y) + ny * nz * x) (Rec.tapCost true)
  let adders := GateResources.seq ax (GateResources.seq (Rec.scale (1 + nx) ay) (Rec.scale (1 + nx + ny) az))
  let slices := [Rec.scale nx (← sliceChild P y z), Rec.scale ny (← sliceChild P x z),
    Rec.scale nz (← sliceChild P x y)]
  return (adders :: taps :: slices).foldl GateResources.seq (← child ⟨x, y, z, false, false, false⟩)

/-- `census3` with explicit fuel (every level narrows every operand). -/
def census3Fuel (P : ShorLoweringPolicy) (Pt : PTPPolicy) : ℕ → Sig3 → StateM Memo GateResources
  | 0, s => pure (leafCost s)
  | fuel + 1, s => do
      match (← get).ptp.lookup s with
      | some r => pure r
      | none =>
          let r ← match Pt.choose (max s.wx (max s.wy s.wz)) with
            | none => pure (leafCost s)
            | some T =>
                let W := limbWidth3 ![s.wx, s.wy, s.wz] T.k
                if W < 1 then pure (leafCost s)
                else
                  let count := pointCount3 P (census3Fuel P Pt fuel)
                    (Rec.limbWidths s.wx T.k W) (Rec.limbWidths s.wy T.k W) (Rec.limbWidths s.wz T.k W)
                    (limbFlags T.k s.fx) (limbFlags T.k s.fy) (limbFlags T.k s.fz)
                  T.pts.foldlM (fun acc pt => return GateResources.seq acc (← count (row T.k pt))) {}
          modify fun m => { m with ptp := (s, r) :: m.ptp }
          pure r

/-- **The census** of the AF PTP call `s` (PP children lowered by `ofPolicyShaved P`). -/
def census3 (P : ShorLoweringPolicy) (Pt : PTPPolicy) (s : Sig3) : GateResources :=
  ((census3Fuel P Pt (s.wx + s.wy + s.wz + 1) s).run {}).1

/-- **Statement.** At every width the census is the resources of the certified circuit. -/
def PTPCensusStmt (P : ShorLoweringPolicy) (Pt : PTPPolicy) : Prop :=
  ∀ (φ : Angle) (wx wy wz : ℕ),
    LowGate.resources shorGateResourceModel
        (PTP.AF.lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ (Reg.interval 0 wx) (Reg.interval wx wy)
          (Reg.interval (wx + wy) wz)) =
      census3 P Pt ⟨wx, wy, wz, true, true, true⟩

/-! ## The document's keys -/

open Lean (Json toJson) in
/-- The `.shave` keys of the PTP document at the board's top call `(n, n, n)`. -/
def shaveJson3 (P : ShorLoweringPolicy) (Pt : PTPPolicy) (certificate : String) (n : ℕ) :
    Except String (List (String × Json)) := do
  let d ← doc P Pt [(n, n, n)]
  let s : Sig3 := ⟨n, n, n, true, true, true⟩
  let r ← docCount3 P d s
  let row := Json.mkObj [("wx", toJson n), ("wy", toJson n), ("wz", toJson n),
    ("h", toJson r.h), ("x", toJson r.x), ("cnot", toJson r.cnot), ("toffoli", toJson r.toffoli),
    ("rz", toJson r.rz), ("census_agrees", toJson (r == census3 P Pt s))]
  pure [("schema", Json.str "forshor.shave/v2"),
    ("policy_schema", Json.str "forshor.ptp-policy-submission/v1"),
    ("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str certificate),
    ("lowerer", Json.str "Shor.PTP.AF.lower"),
    ("pp_lowerer", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy"),
    ("coeff_convention", Json.str "coeff(phi, g, W): g < pp_points indexes the PP policy's concatenated points (Cramer weights); g ≥ pp_points indexes the PTP bands' concatenated points (PTP.AF.weight); W the node's limb width"),
    ("census_convention", Json.str "one row per top call (signed operands): h, x, cnot, toffoli, rz are the structural count of shave_ptp_ir (CPhase = 2 CNOT + 3 Rz, CCPhase = 2 CNOT + 2 Toffoli + 5 Rz, PP calls at AF.Rec.census); census_agrees: it equals AFPTPIR.census3, the count of PTP.AF.lowerW's steps"),
    ("pp_points", toJson (ppBase P)),
    ("shave_census", Json.arr #[row]),
    ("shave_ptp_ir", IR.docJson d)]

end AFPTPIR
end Shor
