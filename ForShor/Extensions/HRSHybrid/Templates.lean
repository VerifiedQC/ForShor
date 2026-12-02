import ForShor.Emit.Balanced.Templates

/-!
# The HRS-PP hybrid in ForShor's IR: built templates

The hybrid core is *built* in the IR's existing vocabulary, like the dispatchers and the balanced
templates (`Emit/Balanced/Templates.lean`), not extracted by reflection: the extractor has no
translation for the hybrid's constructions. Every phase product and every `a = 1` transform of the
core is a call to a template of the unchanged reference document (`phase_product`, `cphase_product`,
`balanced_phase_product`, `balanced_cphase_product`, `qft`); this file adds only

* `scaled_qft` — the `a = −M` transform: `qft`'s body with the twiddle angle `−M · qftPhi(w)`
  (lemma 10s: `scaledCT (policyMiddle P pl) a r = scaledQFTLowering P a r X Z h`);
* `approx_qft` — the hybrid's leading-bit truncated transform `approxCTWith (policyMiddle P pl) t`:
  `qft`'s recursion, the twiddle a policy product on the top `min(·, t)` bits of each half;
* `leading_qft` — ApproxQFT's lowered leading-bit plan `lowerPlan (leadingPlan r t)` (direct `CPhase`
  rotations; its own label);
* `classic_qft` — ApproxQFT's lowered order-truncated plan `lowerPlan (truncPlan r m)` (direct `CPhase`
  on the cross pairs of order `≤ m`; forshor_aqft's `classic m`), in the block only when a slot
  uses it;
* `phase_gradient` — `phaseGradient r (−N)`: one `Phase` per wire, wire `i` at `−2^(i+1) N / 2^n`;
* `hybrid_core` — one controlled hybrid multiplication (`SiteProvider.coreFor`), odd modulus only;
  its `work`/`data` slots and the comparator's four `a = 1` members (`withCmp`) are each
  `qft` or a cut transform; the `a = −M` member is always `scaled_qft`;
* `hybrid_round` (measured entry, one round of ForShor's `forshor.readout-loop/v1` schedule) and
  `shor_hybrid` (coherent entry: exponent Hadamards, `initY1`, one core per exponent bit, ForShor's
  exponent IQFT).

The shells are written out (`computeCopyUncompute A C = A ;; C ;; A†`, `fourierTranslate F G =
F ;; G ;; F†`, `splitActions`); no balanced retargeting is ever applied to these templates (hazard
H2: Step 3's product stays `phase_product`). The even-modulus shape (`highWork ≠ ∅`, P4c) is not
emitted (hazard H1); the emitter refuses a context with `valuation ≠ 0`.

Agreement with the vendored hybrid constructions is checked by evaluation at sampled widths and odd
reference instances (`Verify.lean`), not proved.
-/

namespace Shor
namespace IR
namespace HRSHybrid

/-- How one `work`/`data` family slot is built. -/
inductive QftChoice where
  /-- ForShor's policy QFT on the pools (`qft`). -/
  | exact
  /-- The hybrid's leading-bit truncated CT with the policy middle, cutoff `t` (`approx_qft`). -/
  | approx (t : ℕ)
  /-- ApproxQFT's lowered leading-bit plan, cutoff `t` (`leading_qft`). -/
  | leading (t : ℕ)
  /-- ApproxQFT's lowered order-truncated plan, cutoff `m` (`classic_qft`). -/
  | classic (m : ℕ)
  deriving BEq, DecidableEq, Repr

/-- The cutoffs of the comparator's four `a = 1` members (L3): `wide`
(Step 3 compare, `cmpWide`), `carry` (Step 3 `dataCarry` subtraction, `cmpCarry`), `accum` (Step 4,
`cmpAccum`) and `low` (Step 4 `lowWork` at `a = 1`, `cmpLow`). `none` is ForShor's `qft`; `some t` is
the hybrid's truncated CT `approxCTWith (policyMiddle P pl) t` (`approx_qft`, `SiteProvider.withCmp`).
The `a = −M` member (`cmpScaled`, `scaled_qft`) has no cutoff: it is exact only. -/
structure MemberCuts where
  wide : Option ℕ := none
  carry : Option ℕ := none
  accum : Option ℕ := none
  low : Option ℕ := none
  deriving BEq, DecidableEq, Repr

/-- Some member carries a cutoff. -/
def MemberCuts.any (c : MemberCuts) : Bool :=
  c.wide.isSome || c.carry.isSome || c.accum.isSome || c.low.isSome

/-- The provider the core is emitted for: the balanced root/Step-4 products or the
plain policy products, the template of each `work`/`data` family slot (`qft1`, `qft2`, `qft5`), and
the comparator members' cutoffs (`cmp`). -/
structure Shape where
  balanced : Bool
  q1 : QftChoice := .exact
  q2 : QftChoice := .exact
  q5 : QftChoice := .exact
  cmp : MemberCuts := {}
  /-- The flag-carry Step 3 (`submittedHybridStep3 := .flagCarry`): Step 3 is
  `SiteProvider.stage3Flag` (`Hybrid.Step3.step3FlagG`) instead of `stage3`. -/
  step3Flag : Bool := false
  deriving BEq, DecidableEq, Repr

/-- A comparator member's construction: `qft`, or `approx_qft(t)` (truncated CT only). -/
def memberChoice : Option ℕ → QftChoice
  | none => .exact
  | some t => .approx t

def QftChoice.label : QftChoice → String
  | .exact => "qft"
  | .approx t => s!"approx_qft(t={t})"
  | .leading t => s!"leading_qft(t={t})"
  | .classic m => s!"classic_qft(t={m})"

/-- A one-line name for logs (the comparator members only when one is cut). -/
def Shape.name (s : Shape) : String :=
  s!"{if s.balanced then "balanced" else "policy"} provider, qft1={s.q1.label}, qft2={s.q2.label}, qft5={s.q5.label}" ++
    (if s.cmp.any then
      s!", cmpWide={(memberChoice s.cmp.wide).label}, cmpCarry={(memberChoice s.cmp.carry).label}, \
        cmpAccum={(memberChoice s.cmp.accum).label}, cmpLow={(memberChoice s.cmp.low).label}"
    else "") ++ (if s.step3Flag then ", step3=flag_carry" else "")

def scaledName : String := "scaled_qft"
def approxName : String := "approx_qft"
def leadingName : String := "leading_qft"
def classicName : String := "classic_qft"
def gradientName : String := "phase_gradient"
def coreName : String := "hybrid_core"
def roundName : String := "hybrid_round"
def shorName : String := "shor_hybrid"

private def v (s : String) : WExpr := .var s
private def n (k : ℕ) : WExpr := .lit k
private def pow2 (e : WExpr) : WExpr := .opaque "pow" [.lit 2, e]
private def half (w : WExpr) : WExpr := .div w (n 2)
private def upper (w : WExpr) : WExpr := .sub w (half w)
private def op (name : String) (regs : List RegExpr) (nats : List WExpr := [])
    (angle : Option AExpr := none) : Node :=
  .op name regs nats angle []

/-! ## Shared fragments -/

/-- The policy product of `X × Z` on the pools: zero-extend both operands into their pool, the
product on the grown registers (template `name`, the grown widths and the pools' remaining
capacities), then deallocate — the shape of ForShor's `qft` twiddle and of `Policy.lowerGate` of
`Gate.(C)PhaseProdUsing`. -/
def product (name : String) (ctrl : Option RegExpr) (X Z poolX poolZ : RegExpr)
    (xw zw pX pZ : WExpr) (phi : AExpr) : Node :=
  let xe := RegExpr.ext X poolX
  let ze := RegExpr.ext Z poolZ
  .seq [ op "zeroExtend" [xe] [n 1], op "zeroExtend" [ze] [n 1],
         .call name [.add xw (n 1), .add zw (n 1), .sub pX (n 1), .sub pZ (n 1)] [phi]
           (ctrl.toList ++ [.grow xe (n 1), .grow ze (n 1)]),
         op "zeroDealloc" [ze] [n 1], op "zeroDealloc" [xe] [n 1] ]

/-- The base cases of every transform: `w = 0` is `id`, `w = 1` one `H`. -/
def ctBase (r : RegExpr) (split : Node) : Node :=
  .cond (.eq (v "w") (n 0)) (op "id" [])
    (.cond (.eq (v "w") (n 1)) (op "H" [.qubit r (n 0)]) split)

/-- One Cooley–Tukey split node: right half, twiddle, left half, radix reversal. -/
def ctSplit (r : RegExpr) (right twiddle left : Node) : Node :=
  .seq [right, twiddle, left, op "RadixReverse" [r] [half (v "w")]]

def leftHalf (r : RegExpr) : RegExpr := .activeSlice r (n 0) (half (v "w"))
def rightHalf (r : RegExpr) : RegExpr := .activeSlice r (half (v "w")) (v "w")

/-! ## T1 `scaled_qft` -/

/-- `scaled_qft(w, xWorkW, zWorkW, M)`: `qft` with the twiddle at `−M · qftPhi(w)` (`a = −M`). -/
def scaledQftTemplate : Template :=
  let r := RegExpr.var "r"
  let rec' (w' : WExpr) (half' : RegExpr) : Node :=
    .call scaledName [w', v "xWorkW", v "zWorkW", v "M"] [] [half', .var "xWork", .var "zWork"]
  { name := scaledName
    wParams := ["w", "xWorkW", "zWorkW", "M"]
    aParams := []
    rParams := ["r", "xWork", "zWork"]
    body := ctBase r (ctSplit r (rec' (upper (v "w")) (rightHalf r))
      (product "phase_product" none (leftHalf r) (rightHalf r) (.var "xWork") (.var "zWork")
        (half (v "w")) (upper (v "w")) (v "xWorkW") (v "zWorkW")
        (.neg (.mul (.qftPhi (v "w")) (v "M"))))
      (rec' (half (v "w")) (leftHalf r)))
    provenance := "Hybrid.scaledCT (policyMiddle P pl) (-M) = Hybrid.scaledQFTLowering P (-M) \
      (built, not extracted; forshor-hrs-hybrid lemma 10s)" }

/-! ## T2 `approx_qft` -/

/-- `approx_qft(w, t, xWorkW, zWorkW)`: the twiddle of a split is the policy product on the top
`min(|half|, t)` bits of each half at angle `2 / 2^(min(l,t) + min(r,t))`. -/
def approxQftTemplate : Template :=
  let r := RegExpr.var "r"
  let l := half (v "w")
  let u := upper (v "w")
  let ml := WExpr.min l (v "t")
  let mr := WExpr.min u (v "t")
  let rec' (w' : WExpr) (half' : RegExpr) : Node :=
    .call approxName [w', v "t", v "xWorkW", v "zWorkW"] [] [half', .var "xWork", .var "zWork"]
  { name := approxName
    wParams := ["w", "t", "xWorkW", "zWorkW"]
    aParams := []
    rParams := ["r", "xWork", "zWork"]
    body := ctBase r (ctSplit r (rec' u (rightHalf r))
      (product "phase_product" none (.activeSlice r (.sub l ml) l) (.activeSlice r (.sub (v "w") mr) (v "w"))
        (.var "xWork") (.var "zWork") ml mr (v "xWorkW") (v "zWorkW")
        (.ratio (n 2) (pow2 (.add ml mr))))
      (rec' l (leftHalf r)))
    provenance := "Hybrid.approxCTWith (policyMiddle P pl) t (built, not extracted)" }

/-! ## `leading_qft` (ApproxQFT's plan) -/

/-- `leading_qft(w, t)`: at each split, `CPhase(left[i], right[j], 2·2^(i+j)/2^w)` for the top
`min(|half|, t)` local indices `i`, `j` of each half, `i` outer. -/
def leadingQftTemplate : Template :=
  let r := RegExpr.var "r"
  let l := half (v "w")
  let u := upper (v "w")
  let ml := WExpr.min l (v "t")
  let mr := WExpr.min u (v "t")
  let i := WExpr.add (.sub l ml) (v "i")
  let j := WExpr.add (.sub u mr) (v "j")
  let rec' (w' : WExpr) (half' : RegExpr) : Node :=
    .call leadingName [w', v "t"] [] [half']
  { name := leadingName
    wParams := ["w", "t"]
    aParams := []
    rParams := ["r"]
    body := ctBase r (ctSplit r (rec' u (rightHalf r))
      (.loop "i" (n 0) ml (.loop "j" (n 0) mr
        (op "CPhase" [.qubit r i, .qubit r (.add l j)] []
          (some (.ratio (.mul (n 2) (pow2 (.add i j))) (pow2 (v "w")))))))
      (rec' l (leftHalf r)))
    provenance := "ArithmeticAQFT.lowerPlan (ArithmeticAQFT.leadingPlan r t) (built, not extracted)" }

/-! ## `classic_qft` (ApproxQFT's order-truncated plan) -/

/-- `classic_qft(w, t)`: at each split, `CPhase(left[i], right[j], 2·2^(i+j)/2^w)` for the cross pairs
of order `w − (i + j) ≤ t` (`truncPairs`), `i` outer, `j` from `w − t − i` (truncated at 0). -/
def classicQftTemplate : Template :=
  let r := RegExpr.var "r"
  let l := half (v "w")
  let u := upper (v "w")
  let rec' (w' : WExpr) (half' : RegExpr) : Node :=
    .call classicName [w', v "t"] [] [half']
  { name := classicName
    wParams := ["w", "t"]
    aParams := []
    rParams := ["r"]
    body := ctBase r (ctSplit r (rec' u (rightHalf r))
      (.loop "i" (n 0) l (.loop "j" (.sub (.sub (v "w") (v "t")) (v "i")) u
        (op "CPhase" [.qubit r (v "i"), .qubit r (.add l (v "j"))] []
          (some (.ratio (.mul (n 2) (pow2 (.add (v "i") (v "j")))) (pow2 (v "w")))))))
      (rec' l (leftHalf r)))
    provenance := "ArithmeticAQFT.lowerPlan (ArithmeticAQFT.truncPlan r m) (built, not extracted)" }

/-! ## T3 `phase_gradient` -/

/-- `phase_gradient(n, N)` on `r`: wire `i` gets `Phase(−N · 2^(i+1) / 2^n)` (`phaseGradient r (−N)`). -/
def phaseGradientTemplate : Template :=
  { name := gradientName
    wParams := ["n", "N"]
    aParams := []
    rParams := ["r"]
    body := .loop "i" (n 0) (v "n")
      (op "Phase" [.qubit (.var "r") (v "i")] []
        (some (.neg (.ratio (.mul (v "N") (pow2 (.add (v "i") (n 1)))) (pow2 (v "n"))))))
    provenance := "Hybrid.phaseGradient r (-N) (built, not extracted)" }

/-! ## T4 the core and the entry templates -/

/-- The `work`/`data` family transform of a slot on `r` (width `w'`). -/
def familyCall (q : QftChoice) (r poolX poolZ : RegExpr) (w' pX pZ : WExpr) : Node :=
  match q with
  | .exact => .call "qft" [w', pX, pZ] [] [r, poolX, poolZ]
  | .approx t => .call approxName [w', n t, pX, pZ] [] [r, poolX, poolZ]
  | .leading t => .call leadingName [w', n t] [] [r]
  | .classic m => .call classicName [w', n m] [] [r]

/-- `hybrid_core(c, N, d, w, pX, pZ)` on `ctrl, data, work, flag`: `SiteProvider.coreFor` of the
`shape`'s provider, for an odd modulus. Pools: `poolX = data.reserve[1, 1 + pX)`,
`poolZ = work.reserve[1, 1 + pZ)` (`canonicalPools`). -/
def coreTemplate (shape : Shape) : Template :=
  let d := v "d"
  let w := v "w"
  let pX := v "pX"
  let pZ := v "pZ"
  let N := v "N"
  let c := v "c"
  let data := RegExpr.var "data"
  let work := RegExpr.var "work"
  let ctrl := RegExpr.var "ctrl"
  let flagQ := RegExpr.qubit (.var "flag") (n 0)
  let poolX := RegExpr.reserveSlice data (n 1) (.add (n 1) pX)
  let poolZ := RegExpr.reserveSlice work (n 1) (.add (n 1) pZ)
  let W := RegExpr.activeSlice work (n 0) w
  let Dat := RegExpr.activeSlice data (n 0) d
  let D := RegExpr.activeSlice (.grow data (n 1)) (n 0) (.add d (n 1))
  let wide := RegExpr.grow (.ext D (.qubit work (n 0))) (n 1)
  let accum := RegExpr.grow (.ext Dat (.reserveSlice work (n 0) (n 1))) (n 1)
  let helper3 := RegExpr.qubit work (n 0)
  let top := RegExpr.qubit (.reserveSlice data (n 0) (n 1)) (n 0)
  let helper4 := RegExpr.qubit (.reserveSlice work (n 0) (n 1)) (n 0)
  let rootC := if shape.balanced then IR.Balanced.balancedName true else "cphase_product"
  let rootU := if shape.balanced then IR.Balanced.balancedName false else "phase_product"
  let site4 := rootU
  let fam (q : QftChoice) (r : RegExpr) (w' : WExpr) : Node := familyCall q r poolX poolZ w' pX pZ
  let hadamards := Node.loop "i" (n 0) w (op "H" [.qubit work (.sub (.sub w (n 1)) (v "i"))])
  let phi1 := AExpr.ratio (.mul (n 2) (.opaque "mod" [.sub (.add c N) (n 1), N])) N
  let phi2 := AExpr.mul (.qftPhi (.add w (.add d (n 1)))) N
  let phi5 := AExpr.ratio (.mul (n 2) (.opaque "mod" [.opaque "step5Const" [c, N], N])) N
  let load := product rootC (some ctrl) Dat W poolX poolZ d w pX pZ phi1
  let subtract := product rootU none W D poolX poolZ w (.add d (n 1)) pX pZ phi2
  let unload := product rootC (some ctrl) D W poolX poolZ (.add d (n 1)) w pX pZ phi5
  -- Step 3: comparison on `wide` (A = Fw ;; G ;; Fw†), then the `dataCarry` subtraction with P3;
  -- `Fw`, `Fd` are the comparator members `cmpWide`, `cmpCarry`
  let Fw := fam (memberChoice shape.cmp.wide) wide (.add d (n 2))
  let A := Node.seq [Fw, .call gradientName [.add d (n 2), N] [] [wide], .adj Fw]
  let C := op "CNOT" [helper3, flagQ]
  let Fd := fam (memberChoice shape.cmp.carry) D (.add d (n 1))
  let p3 := product "phase_product" none (.var "flag") D poolX poolZ (n 1) (.add d (n 1)) pX pZ
    (.neg (.ratio (.mul (n 2) N) (pow2 (.add d (n 1)))))
  let step3 := Node.seq [.seq [.seq [C, .seq [A, C, .adj A]], op "X" [flagQ]], .seq [Fd, p3, .adj Fd]]
  -- the flag-carry Step 3 (`Step3.step3FlagG`): translation by −N on `flagWord = dataCarry ++ [flag]`
  -- (`Fw'` = `cmpWide` there, one gradient), the `+N` translation on `dataCarry` controlled by the
  -- flag (P3 at `+2N/2^(d+1)`), `X flag`; no helper, no CNOT
  let flagWord := RegExpr.grow (.ext D flagQ) (n 1)
  let FwF := fam (memberChoice shape.cmp.wide) flagWord (.add d (n 2))
  let p3F := product "phase_product" none (.var "flag") D poolX poolZ (n 1) (.add d (n 1)) pX pZ
    (.ratio (.mul (n 2) N) (pow2 (.add d (n 1))))
  let step3F := Node.seq [.seq [FwF, .call gradientName [.add d (n 2), N] [] [flagWord], .adj FwF],
    .seq [Fd, p3F, .adj Fd], op "X" [flagQ]]
  -- Step 4: the streamed comparator, `lowWork = work` (odd modulus); `Fz`, `F1` are the members
  -- `cmpAccum`, `cmpLow`; `Fa` (`a = −M`, `cmpScaled`) is exact only
  let Fz := fam (memberChoice shape.cmp.accum) accum (.add d (n 1))
  let Fa := Node.call scaledName [w, pX, pZ, N] [] [W, poolX, poolZ]
  let F1 := fam (memberChoice shape.cmp.low) W w
  let pa := product site4 none W accum poolX poolZ w (.add d (n 1)) pX pZ
    (.neg (.ratio (.mul (n 2) N) (pow2 (.add w (.add d (n 1))))))
  let pb := product site4 none W accum poolX poolZ w (.add d (n 1)) pX pZ
    (.neg (.ratio (n 2) (pow2 (.add w (.add d (n 1))))))
  let body := Node.seq [Fz, pa, .seq [Fa, .adj F1], pb, .adj Fz]
  let mask := Node.seq [op "X" [top], op "Toffoli" [top, helper4, flagQ], op "X" [top]]
  let step4 := Node.seq [mask, .seq [body, mask, .adj body]]
  { name := coreName
    wParams := ["c", "N", "d", "w", "pX", "pZ"]
    aParams := []
    rParams := ["ctrl", "data", "work", "flag"]
    body := .seq [
      .seq [hadamards, load, .adj (fam shape.q1 W w)],
      .seq [fam shape.q2 D (.add d (n 1)), subtract, .adj (fam shape.q2 D (.add d (n 1)))],
      (if shape.step3Flag then step3F else step3),
      step4,
      .adj (.seq [hadamards, unload, .adj (fam shape.q5 W w)]) ]
    provenance := s!"Hybrid.SiteProvider.{if shape.step3Flag then "coreForFlag" else "coreFor"} of the \
      {if shape.balanced then "balanced" else "policy"} provider (built, not extracted; odd modulus)" }

/-- `hybrid_round(a, N, rounds, j, yW, workW, pX, pZ)`: round `j` of the measured readout's multiply
step, the core with multiplier `a^(2^(rounds−1−j)) mod N`. -/
def roundTemplate : Template :=
  { name := roundName
    wParams := ["a", "N", "rounds", "j", "yW", "workW", "pX", "pZ"]
    aParams := []
    rParams := ["ctrl", "y", "work", "flag"]
    body := .call coreName
      [.opaque "modpow" [v "a", .sub (.sub (v "rounds") (n 1)) (v "j"), v "N"], v "N", v "yW",
        v "workW", v "pX", v "pZ"] []
      [.var "ctrl", .var "y", .var "work", .var "flag"]
    provenance := "Hybrid.measuredCircuit's round multiplier (built, not extracted)" }

/-- `shor_hybrid(a, N, xW, yW, workW, pX, pZ)`: `H_reg x ;; initY1 ;; Π_e core(a^(2^e), x[e]) ;;
IQFT x`, the exponent IQFT on `x`'s own reserve as in ForShor's `shor`. -/
def shorTemplate : Template :=
  let x := RegExpr.var "x"
  let xw := v "xW"
  { name := shorName
    wParams := ["a", "N", "xW", "yW", "workW", "pX", "pZ"]
    aParams := []
    rParams := ["x", "y", "work", "flag"]
    body := .seq [
      .loop "i" (n 0) xw (op "H" [.qubit (.activeSlice x (n 0) xw) (.sub (.sub xw (n 1)) (v "i"))]),
      .cond (.eq (v "yW") (n 0)) (op "id" []) (op "X" [.qubit (.activeSlice (.var "y") (n 0) (v "yW")) (n 0)]),
      .loop "e" (n 0) xw
        (.call coreName [.opaque "modpow" [v "a", v "e", v "N"], v "N", v "yW", v "workW", v "pX", v "pZ"] []
          [.qubit (.activeSlice x (n 0) xw) (v "e"), .var "y", .var "work", .var "flag"]),
      .adj (.call "qft" [xw, .opaque "qftXWork" [xw], .opaque "qftZWork" [xw]] []
        [.activeSlice x (n 0) xw, .reserveSlice x (n 0) (.opaque "qftXWork" [xw]),
          .reserveSlice x (.opaque "qftXWork" [xw]) (.add (.opaque "qftXWork" [xw]) (.opaque "qftZWork" [xw]))]) ]
    provenance := "Hybrid.coherentCircuit with the core per exponent bit (built, not extracted)" }

def QftChoice.isClassic : QftChoice → Bool
  | .classic _ => true
  | _ => false

/-- Some `work`/`data` slot of the shape is `classic_qft`. -/
def Shape.usesClassic (s : Shape) : Bool := s.q1.isClassic || s.q2.isClassic || s.q5.isClassic

/-- Every hybrid template of a shape: the four transform/gradient templates, the core, both entries, and
`classic_qft` when a slot uses it (so a shape without it prints the block it printed before the classic cut existed). -/
def templates (shape : Shape) : List Template :=
  [scaledQftTemplate, approxQftTemplate, leadingQftTemplate, phaseGradientTemplate,
    coreTemplate shape, roundTemplate, shorTemplate] ++
  (if shape.usesClassic then [classicQftTemplate] else [])

/-- The opaque functions the hybrid templates call (a subset of the reference document's). -/
def opaqueFns : List (String × ℕ) :=
  [("pow", 2), ("mod", 2), ("modpow", 3), ("step5Const", 2), ("qftXWork", 1), ("qftZWork", 1)]

/-- The hybrid block's own document (it calls the reference document's templates by name). -/
def doc (shape : Shape) (measured : Bool) : Doc :=
  { templates := templates shape, opaqueFns := opaqueFns, entry := if measured then roundName else shorName }

/-- The reference document with the hybrid templates added: what `instantiate` and `wellFormed` run on. -/
def withReference (ref : Doc) (shape : Shape) (measured : Bool) : Doc :=
  { ref with templates := ref.templates ++ templates shape
             entry := if measured then roundName else shorName }

end HRSHybrid
end IR
end Shor
