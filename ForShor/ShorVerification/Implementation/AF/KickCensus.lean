import ForShor.ShorVerification.Implementation.AF.Census
import ForShor.ShorVerification.Implementation.AF.KickLower

/-!
# The kick-form census and the choice of the gradient (K1 §1.6; lane K)

`KRec.census P t mstar ctrl wx wz` is the census of the kick-form lowering of a signed phase product on `wx × wz`
operands (`AF.KickLower.prodOps`): site kicks, register kicks by `(m, signed)`, the `and` form's ANDs (each one
`Toffoli` pair onto the transient), the CNOTs and the adders' Toffolis. It is a recursion on **widths only** with the
structure of `AF.Rec.census` (P-AF5) and the counts of `build_scope/b2b3/b2law.py` (`ublock`, `inst`, `leaf`, `comp`,
`call_child`, `pp`), so it is kernel-evaluable at 2048. It is **printed, not certified**: that it is the census of the
lowered stream is checked by cells (`Emit/Tests/ShaveKickLower.lean`), not proved.

`KSelect` is the published rule for `W`, `g`, `mstar` at δ = 1e-2 (`price_b2.uniform_b`; the B2r search of
`shave_kick.price_pp`: per guard offset the smallest fitting `W`, then the cheapest deterministic phase T).
-/

namespace Shor
namespace AF
namespace KRec

open Rec KickLower

/-- The kick census. `reg` lists `((m, signed), count)`. -/
structure KCensus where
  site : ℕ := 0
  ands : ℕ := 0
  cnot : ℕ := 0
  tof : ℕ := 0
  reg : List ((ℕ × Bool) × ℕ) := []
  deriving Repr, BEq, Inhabited

def addReg (l : List ((ℕ × Bool) × ℕ)) (k : ℕ × Bool) (n : ℕ) : List ((ℕ × Bool) × ℕ) :=
  if l.any (·.1 == k) then l.map fun e => if e.1 == k then (e.1, e.2 + n) else e else l ++ [(k, n)]

def KCensus.add (a b : KCensus) : KCensus :=
  { site := a.site + b.site, ands := a.ands + b.ands, cnot := a.cnot + b.cnot, tof := a.tof + b.tof,
    reg := b.reg.foldl (fun l e => addReg l e.1 e.2) a.reg }

instance : Add KCensus := ⟨KCensus.add⟩

def sumC (l : List KCensus) : KCensus := l.foldl (· + ·) {}

/-- `n` register-bit kicks, whole or bit by bit. -/
def regC (mstar m : ℕ) (s : Bool) (n : ℕ) : KCensus :=
  if mstar ≤ m then { reg := [((m, s), n)] } else { site := m * n }

/-- `n` uncontrolled blocks against `regs` (`b2law.ublock`). -/
def ublockC (mstar : ℕ) (regs : List (ℕ × Bool)) (n : ℕ) : KCensus :=
  sumC ({ site := n } :: regs.map fun r => ({ cnot := 2 * r.1 * n } : KCensus) + regC mstar r.1 r.2 n)

/-- One tap instance (`b2law.inst`, the `and` form): blocks `(count, regs)`, then one flush of every partner. -/
def instC (ctrl : Bool) (mstar : ℕ) (blocks : List (ℕ × List (ℕ × Bool))) (union : List (ℕ × Bool)) : KCensus :=
  let blocks := (blocks.map fun b => (b.1, b.2.filter (0 < ·.1))).filter fun b => 0 < b.1 && !b.2.isEmpty
  if blocks.isEmpty then {}
  else
    sumC (blocks.map fun b => ublockC mstar b.2 b.1 + (if ctrl then { ands := b.1 } else {})) +
      sumC ((union.filter (0 < ·.1)).map fun r => regC mstar r.1 r.2 1)

/-- The CPhase-grid leaf (`leafK`). -/
def leafC (ctrl : Bool) (mstar wx wz : ℕ) (sz : Bool) : KCensus :=
  if wx = 0 ∨ wz = 0 then {} else instC ctrl mstar [(wx, [(wz, sz)])] [(wz, sz)]

/-- The compensation taps of a child call. -/
def compC (ctrl : Bool) (mstar wx wz : ℕ) (sx sz : Bool) : KCensus :=
  if !sx && !sz then instC ctrl mstar [(1, [(wz - 1, false)]), (1, [(wx - 1, false)])] [(wz - 1, false), (wx - 1, false)]
  else if !sx then instC ctrl mstar [(1, [(wz, true)])] [(wz, true)]
  else if !sz then instC ctrl mstar [(1, [(wx, true)])] [(wx, true)]
  else {}

/-- An adder's CNOTs and Toffolis, departure and return (`AF.Rec.adderCost`). -/
def adderC (a : ℕ) : KCensus := { cnot := 8 * a - 2, tof := 4 * a - 2 }

/-- A child call: compensation, then the child (narrower) or the leaf. -/
def callChildC (ctrl : Bool) (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (bound cx cz : ℕ) (sx sz : Bool) : KCensus :=
  if cx = 0 ∨ cz = 0 then {}
  else compC ctrl mstar cx cz sx sz + (if max cx cz < bound then ch cx cz else leafC ctrl mstar cx cz true)

/-- A multi-entry point (`evalPPK` on two rows). -/
def multiC (ctrl : Bool) (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (bound : ℕ) (r : List ℤ) (wsx wsz : List ℕ)
    (fl : List Bool) : KCensus :=
  match planRow r fl with
  | none => {}
  | some rp =>
      let sx := sideShape wsx fl rp
      let sz := sideShape wsz fl rp
      let regsX := (support r).map fun j => (wsz.getD j 0, fl.getD j false)
      let mdx := wsx.getD rp.d 0 - 1
      let mdz := wsz.getD rp.d 0 - 1
      sumC ((sx.2 ++ sz.2).map adderC) +
        instC ctrl mstar [(sx.1 + sx.2.length, regsX)] regsX +
        instC ctrl mstar [(sz.1 + sz.2.length, [(mdx, false)])] [(mdx, false)] +
        callChildC ctrl mstar ch bound mdx mdz false false

def pointC (ctrl : Bool) (mstar : ℕ) (ch : ℕ → ℕ → KCensus) (bound : ℕ) (r : List ℤ) (wsx wsz : List ℕ)
    (fl : List Bool) : KCensus :=
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then
        callChildC ctrl mstar ch bound (wsx.getD j 0) (wsz.getD j 0) (fl.getD j false) (fl.getD j false)
      else multiC ctrl mstar ch bound r wsx wsz fl
  | _ => multiC ctrl mstar ch bound r wsx wsz fl

/-- `KickLower.pick` on widths only. -/
def pickW (P : ShorLoweringPolicy) : ShorLoweringTree → ℕ → ℕ → Option (ToomCookTable × (ℕ → ShorLoweringTree))
  | .leaf, _, _ => none
  | .bands, wx, wz =>
      match P.choose (max wx wz) with
      | none => none
      | some T => if shaveable T wx wz then some (T, fun _ => .bands) else none
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => none
      | some T =>
          if arity = q T.k ∧ shaveable T wx wz = true then
            some (T, fun l => if hl : l < arity then children ⟨l, hl⟩ else .leaf)
          else none

/-- The census with fuel (each level narrows the operands). Signed operands, as `prodOps`. -/
def censusFuel (P : ShorLoweringPolicy) (ctrl : Bool) (mstar : ℕ) :
    ℕ → ShorLoweringTree → ℕ → ℕ → KCensus
  | 0, _, wx, wz => leafC ctrl mstar wx wz true
  | fuel + 1, t, wx, wz =>
      match pickW P t wx wz with
      | none => leafC ctrl mstar wx wz true
      | some (T, ch) =>
          let W := min (wx / T.k) (wz / T.k)
          let wsx := limbWidths wx T.k W
          let wsz := limbWidths wz T.k W
          let fl := limbFlags T.k true
          sumC ((List.range T.pts.length).map fun l =>
            pointC ctrl mstar (fun cx cz => censusFuel P ctrl mstar fuel (ch l) cx cz) (max wx wz)
              (row T.k (T.pts.getD l (.int 0))) wsx wsz fl)

/-- **The kick census** of the (controlled) signed product on `wx × wz` operands under the tree `t`. -/
def census (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar : ℕ) (ctrl : Bool) (wx wz : ℕ) : KCensus :=
  censusFuel P ctrl mstar (wx + wz + 1) t wx wz

/-- The census of an expanded kick stream, counted op by op (the cells' reference). `t` is the transient. -/
def streamCensus (t : ℕ) (ops : List KickForm.KOp) : KCensus :=
  sumC (ops.map fun o => match o with
    | .kick _ _ => ({ site := 1 } : KCensus)
    | .kreg Q s _ => { reg := [((Q.length, s), 1)] }
    | .cnot _ _ => { cnot := 1 }
    | .tof _ _ tg => if tg = t then {} else { tof := 1 }
    | _ => {}) +
  { ands := (ops.filter fun o => match o with | .tof _ _ tg => tg == t | _ => false).length / 2 }

/-! ## Rounding ledger and the choice of `W`, `g`, `mstar` (δ = 1e-2) -/

/-- `π`, rounded up (`price_b2.PI_UP`). -/
def piUp : ℚ := 314159265358979323846264338328 / 100000000000000000000000000000

/-- The worst-case error units of a census (`sites/2 + Σ unitsStar(m, s, G(m, s))`, units of `2^-W` turn). -/
def units (p : KParams) (c : KCensus) : ℚ :=
  (c.site : ℚ) / 2 + (c.reg.map fun e => (e.2 : ℚ) * KickForm.unitsStar e.1.1 e.1.2 (p.G e.1.1 e.1.2)).sum

/-- The rounding claim in radians (`2 π_up · units / 2^W`). -/
def rounding (p : KParams) (c : KCensus) : ℚ := 2 * piUp * units p c / 2 ^ p.W

/-- The deterministic phase T of a census (`4(W−3)+1` per site, `4 andsStar(W, G)` per register kick). -/
def phaseT (p : KParams) (c : KCensus) : ℕ :=
  c.site * siteT p.W + (c.reg.map fun e => e.2 * regT p e.1.1 e.1.2).sum

/-- The one rotation pool at δ = 1e-2: `ROTATION_FRACTION · δ = 1/200`. -/
def pool : ℚ := 1 / 200

/-- AF-B2u's gradient (`uniform_b`): the smallest `b ∈ [4, 64]` with `π_up · S / 2^b ≤ claim`. -/
def chooseB2u (S : ℕ) (claim : ℚ) : Option ℕ :=
  (List.range 61).map (· + 4) |>.find? fun b => decide (piUp * S / 2 ^ b ≤ claim)

/-- AF-B2r's `(W, g, mstar)`: per `g ∈ [0, 4]` the smallest `W ∈ [4, 64]` whose rounding fits `claim` (with `mstar`
the declared threshold, or `mstarFor (W, g)`), then the least deterministic phase T + 4·TOF (ties: smaller `g`).
`cen mstar` is the census at that threshold. -/
def chooseB2r (cen : ℕ → KCensus) (declared : Option ℕ) (claim : ℚ) : Option (KParams × ℕ) :=
  -- the census once per distinct threshold (a census at 2048 is the expensive part)
  let grid := (List.range 5).flatMap fun g => (List.range 61).map fun i =>
    let p : KParams := { W := i + 4, g := g }
    (p, declared.getD (mstarFor p))
  let thresholds := (grid.map (·.2)).eraseDups
  let table := thresholds.map fun ms => (ms, cen ms)
  let cenOf (ms : ℕ) : KCensus := ((table.find? (·.1 == ms)).map (·.2)).getD (cen ms)
  let perG := (List.range 5).filterMap fun g =>
    (grid.filter (·.1.g == g)).findSome? fun (p, ms) =>
      let c := cenOf ms
      if rounding p c ≤ claim then some (p, ms, phaseT p c + 4 * c.tof) else none
  (perG.foldl (fun (best : Option (KParams × ℕ × ℕ)) e =>
    match best with
    | none => some e
    | some b => if e.2.2 < b.2.2 then some e else some b) none).map fun e => (e.1, e.2.1)

end KRec
end AF
end Shor
