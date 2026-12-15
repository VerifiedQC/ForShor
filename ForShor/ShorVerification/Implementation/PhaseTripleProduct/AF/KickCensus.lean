import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Kick
import ForShor.ShorVerification.Implementation.AF.KickCensus
import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFKickBoardQ

/-!
# The kick-form PTP: width-only census, the board's kick choice, the `shave_kick` block (B-PTP; lane B)

`ptpCensus` is `PTPKick.lowerKW`'s stream counted on widths only, built from lane K's census pieces (`KRec.leafC`,
`instC`, `callChildC`, `adderC`, `KRec.census` for the PP children): the leaf's three grids; per node point the three
sides' adders, one **controlled** slice per departure bit (PT1: the two-row product `multi2C`; PT2: the register-row
product `regRowC`; PT3: a child call), and the child triple product. It is printed, not certified; the cells
(`KickTests.lean`) compare it with `KRec.streamCensus` of the expanded stream.

`ptpKick` is the PTP board's `(W, g, mstar)` at δ = 1e-2 (K's `chooseB2u` / `chooseB2r` on the PTP census, the same
claim `pool / 2`), and `kickJsonPTP` its `shave_kick` block. **Q = 3n + 1 + |cat| + |car|**: the operands, the transient
(the controlled slices' `and` form; no idle flag on the PTP board), the catalyst and the carries.
-/

namespace Shor
namespace PTP
namespace AF
namespace PTPKick

open Shor.AF Shor.AF.Rec Shor.AF.KRec Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickDoc
open Shor.AF.KickBoardQ (scaleC)

/-- `KRec.multiC` with separate flags for the two rows (`evalPPK` on `(.row r Yl gy) (.row r Zl gz)`). -/
def multi2C (ctrl : Bool) (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (r : List ℤ) (wsx wsz : List ℕ) (fx fz : List Bool) :
    KCensus :=
  match planRow r fx, planRow r fz with
  | some px, some pz =>
      let sx := sideShape wsx fx px
      let sz := sideShape wsz fz pz
      let regsX := (support r).map fun j => (wsz.getD j 0, fz.getD j false)
      let mdx := wsx.getD px.d 0 - 1
      let mdz := wsz.getD pz.d 0 - 1
      sumC ((sx.2 ++ sz.2).map adderC) +
        instC ctrl mstar [(sx.1 + sx.2.length, regsX)] regsX +
        instC ctrl mstar [(sz.1 + sz.2.length, [(mdx, false)])] [(mdx, false)] +
        callChildC ctrl mstar ch (2 ^ 30) mdx mdz false false
  | _, _ => {}

/-- A register against a row (`evalPPzK (.reg X sx) (.row r L f)`). -/
def regRowC (ctrl : Bool) (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (wX : ℕ) (sX : Bool) (r : List ℤ) (wsz : List ℕ)
    (fz : List Bool) : KCensus :=
  match planRow r fz with
  | none => {}
  | some pz =>
      let sz := sideShape wsz fz pz
      let mdz := wsz.getD pz.d 0 - 1
      sumC (sz.2.map adderC) + instC ctrl mstar [(sz.1 + sz.2.length, [(wX, sX)])] [(wX, sX)] +
        callChildC ctrl mstar ch (2 ^ 30) wX mdz sX false

/-- The PTP leaf's census (`leafK3`). -/
def leaf3C (mstar wx wy wz : ℕ) (fz : Bool) : KCensus :=
  -- Preserve the empty histogram at zero multiplicity, including for a register-kick threshold.
  let pairs := if wx * wy = 0 then ({} : KCensus) else
    scaleC (wx * wy) (({ cnot := 2 } : KCensus) + leafC false mstar 1 wz fz)
  pairs +
    leafC false mstar wx wz fz + leafC false mstar wy wz fz

/-- The census of one kick-form point (`pointStepsK`), the child triple product through `rec`. -/
def point3C (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (rec : ℕ → ℕ → ℕ → Bool → Bool → Bool → KCensus) (r : List ℤ)
    (wsx wsy wsz : List ℕ) (gx gy gz : List Bool) : KCensus :=
  match support r with
  | [j] => rec (wsx.getD j 0) (wsy.getD j 0) (wsz.getD j 0) (gx.getD j false) (gy.getD j false) (gz.getD j false)
  | _ =>
      match planRow r gx, planRow r gy, planRow r gz with
      | some px, some py, some pz =>
          let shx := sideShape wsx gx px
          let shy := sideShape wsy gy py
          let shz := sideShape wsz gz pz
          let mx := wsx.getD px.d 0 - 1
          let my := wsy.getD py.d 0 - 1
          let mz := wsz.getD pz.d 0 - 1
          let nx := shx.1 + shx.2.length
          let ny := shy.1 + shy.2.length
          let nz := shz.1 + shz.2.length
          sumC ((shx.2 ++ shy.2 ++ shz.2).map adderC) +
            scaleC nx (multi2C true mstar ch r wsy wsz gy gz) +
            scaleC ny (regRowC true mstar ch mx false r wsz gz) +
            scaleC nz (callChildC true mstar ch (2 ^ 30) mx my false false) +
            rec mx my mz false false false
      | _, _, _ => {}

/-- **The kick-form PTP census** with fuel (the recursion of `lowerFuelKW`). -/
def ptpCensusFuel (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (mstar : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → KCensus
  | 0, wx, wy, wz, _, _, fz => leaf3C mstar wx wy wz fz
  | fuel + 1, wx, wy, wz, fx, fy, fz =>
      match Pt.choose (max wx (max wy wz)) with
      | none => leaf3C mstar wx wy wz fz
      | some T =>
          let W := limbWidth3 ![wx, wy, wz] T.k
          if W < 1 then leaf3C mstar wx wy wz fz
          else
            sumC ((List.range T.pts.length).map fun l =>
              point3C mstar (fun cx cz => KRec.census Pp .bands mstar true cx cz)
                (fun a b c ga gb gc => ptpCensusFuel Pt Pp mstar fuel a b c ga gb gc)
                (row T.k (T.pts.getD l (.int 0))) (limbWidths wx T.k W) (limbWidths wy T.k W)
                (limbWidths wz T.k W) (limbFlags T.k fx) (limbFlags T.k fy) (limbFlags T.k fz))

def ptpCensus (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (mstar wx wy wz : ℕ) : KCensus :=
  ptpCensusFuel Pt Pp mstar (wx + wy + wz + 1) wx wy wz true true true

/-! ## The board's choice and its block -/

/-- The PTP board's kick choice at `n × n × n`: `none` when the declarations select no kick form or no gradient fits. -/
def ptpKick (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (prim : PrimitiveSynthesis) (l : PhaseLeaf) (n : ℕ) :
    Option PPKick :=
  match KScopes.ofDecl true prim l {} .product with
  | none => none
  | some .b3 =>
      let c := ptpCensus Pt Pp bigMstar n n n
      some { form := .b3, p := none, mstar := none, lay := layout n 0 0, census := c,
             claim := pool / 2, rounding := 0, Q := 3 * n + 1 }
  | some .b2u =>
      let c := ptpCensus Pt Pp bigMstar n n n
      (chooseB2u c.site (pool / 2)).map fun b =>
        let p : KParams := { W := b, g := 0 }
        { form := .b2u, p := some p, mstar := none, lay := layout n (b - 3) (b - 3), census := c,
          claim := pool / 2, rounding := piUp * c.site / 2 ^ b, Q := 3 * n + 1 + 2 * (b - 3) }
  | some (.b2r k) =>
      (chooseB2r (fun ms => ptpCensus Pt Pp ms n n n) (if k = 0 then none else some k) (pool / 2)).map fun (p, ms) =>
        let c := ptpCensus Pt Pp ms n n n
        let carW := if c.reg.isEmpty then p.W - 3 else p.W - 2
        { form := .b2r ms, p := some p, mstar := some ms, lay := layout n p.W carW, census := c,
          claim := pool / 2, rounding := rounding p c, Q := 3 * n + 1 + p.W + carW }

/-- The plain PTP's qubit status (m1): `shaved_card` bounds the used qubits by `3n`. -/
def plainBoundStatus : String :=
  "Lean-certified upper bound: Q ≤ 6,144 (Shor.PTP.AF.shaved_card): at most 3n used qubits (usedQubits.card ≤ " ++
    "X.width + Y.width + Z.width; with Shor.PTP.AF.shaved_qubits, only the operands)"

/-- The plain PTP label (`AFSym.ptpLabel`) under the m1 rule: `lean_qubits_status` the bound; `qubits_status` the bound
too, except under a measured synthesis (derived, the ancilla is outside the bound), keeping the direct-synthesis note. -/
def plainLabel (lab : Lean.Json) : Lean.Json :=
  let qs := (lab.getObjValAs? String "qubits_status").toOption.getD ""
  let direct := " (direct synthesis adds no qubit)"
  lab.mergeObj (Lean.Json.mkObj [("lean_qubits_status", Lean.Json.str plainBoundStatus),
    ("lean_qubits_rule", Lean.Json.str "3n used-qubit upper bound; no synthesis ancilla"),
    ("qubits_status", Lean.Json.str (if qs.startsWith "derived" then qs
      else if qs.endsWith direct then plainBoundStatus ++ direct else plainBoundStatus))])

/-- The kick-form PTP's qubit status (owner ruling m1): `ptpKick_peak` bounds the peak by `3n + 1 + |cat| + |car|`, the
printed `Q`, for every non-AF-B3 form (AF-B2u: `B2uWidths3OK`, met at n = 2048 by `board2048_b2uWidths`); AF-B3 is
outside it (derived). -/
def ptpKickQStatus (k : PPKick) : String :=
  match k.form with
  | .b3 => "derived (not Lean-certified): Shor.PTP.AF.PTPKick.ptpKick_peak excludes AF-B3 (f ≠ .b3)"
  | _ => s!"Lean-certified upper bound: Q ≤ {Shor.AF.KickBoardQ.fmtNat k.Q} (Shor.PTP.AF.PTPKick.ptpKick_peak): " ++
      "PTPKickPeakStmt (with Shor.AF.pp_kick_peak) bounds the peak by 3n + 1 + |cat| + |car|"

/-- The PTP label in kick form: `qubits` (and `lean_qubits`, `qubits_strict`) the kick-form PTP's `Q`, plus the measured
synthesis ancilla the label carried; the plain 3n figure as `qubits_plain` / `lean_qubits_plain` beside `theorem_plain`;
the theorem `ptpKick_peak` where it bounds the printed `Q` (`ptpKickQStatus`). -/
def kickLabel (k : PPKick) (lab : Lean.Json) : Lean.Json :=
  let oldQ := (lab.getObjValAs? Nat "qubits").toOption.getD 0
  let oldLean := (lab.getObjValAs? Nat "lean_qubits").toOption.getD oldQ
  let q := k.Q + (oldQ - oldLean)
  let st := ptpKickQStatus k
  let qs := (lab.getObjValAs? String "qubits_status").toOption.getD ""
  let thm := (lab.getObjValAs? String "theorem").toOption.getD ""
  lab.mergeObj (Lean.Json.mkObj [("qubits_plain", (oldQ : Lean.Json)), ("lean_qubits_plain", (oldLean : Lean.Json)),
    ("theorem_plain", Lean.Json.str thm),
    ("theorem", Lean.Json.str (match k.form with | .b3 => "none (derived)" | _ => "Shor.PTP.AF.PTPKick.ptpKick_peak")),
    ("lean_qubits", (k.Q : Lean.Json)), ("qubits", (q : Lean.Json)), ("qubits_strict", ((q + 1 : ℕ) : Lean.Json)),
    ("lean_qubits_status", Lean.Json.str st),
    ("qubits_status", Lean.Json.str (if oldQ != oldLean && qs.startsWith "derived" then qs else st)),
    ("scope", Lean.Json.str ("the kick-form PTP's peak at n = 2048: 3n + 1 (the slices' fresh transient) + the " ++
      "catalyst + the carries"))])

open Lean (Json) in
/-- **The PTP board's `shave_kick` block** (K's `kickJson` with the PTP lowerer, the fresh transient and the P-AF18
certificate status), its qubit status the m1 bound (`ptpKickQStatus`). -/
def kickJsonPTP (l : PhaseLeaf) (k : PPKick) : Json :=
  let blk := KickDoc.kickJson "ptp" l k KickDoc.kickIrOmitted
  (blk.mergeObj (Json.mkObj [("qubits", (blk.getObjValD "qubits").mergeObj (Json.mkObj [
      ("status", Json.str (ptpKickQStatus k))]))])).mergeObj (Json.mkObj [
    ("lowerer", Json.str "Shor.PTP.AF.PTPKick.circuitK"),
    ("transient", Json.mkObj [("host", Json.str "fresh"), ("qubit", (k.lay.t : Json))]),
    ("census_status", Json.str "printed: Shor.PTP.AF.PTPKick.ptpCensus (equality with the lowered stream is checked by cells, not proved)"),
    ("certificate", Json.mkObj [("status", Json.str "certified: Shor.PTP.AF.PTPKick.ptpKick_run, ptpKick_ket, ptpKick_diag (P-AF18 run 1); the peak bound Shor.PTP.AF.PTPKick.ptpKick_peak (by hand)"),
      ("theorems", Json.arr #[Json.str "Shor.PTP.AF.PTPKick.ptpKick_run : PTPKickRunStmt",
        Json.str "Shor.PTP.AF.PTPKick.ptpKick_ket : PTPKickExactKetStmt qs",
        Json.str "Shor.PTP.AF.PTPKick.ptpKick_diag : PTPKickDiagStmt qs",
        Json.str "Shor.PTP.AF.PTPKick.ptpKick_peak : PTPKickPeakStmt (the peak <= 3n + 1 + |cat| + |car|, an upper bound; AF-B2u under B2uWidths3OK, met at n = 2048: board2048_b2uWidths)"]),
      ("module", Json.str "ForShor/ShorVerification/Implementation/PhaseTripleProduct/AF/KickProofs.lean")])])

end PTPKick
end AF
end PTP
end Shor
