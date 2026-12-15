import ForShor.Emit.Reflect.AFShorDoc

/-!
# The quotient-stream `.shave` document: `shave_quotient_readout_round` and the W1 templates (lane Q)

The `.shave` full-board document for a quotient-stream profile (`ShaveRule.shaveQuotient`) prints the circuit it is
priced on. One semiclassical round is J5's `shave_readout_round` with Steps 3 and 4 replaced, and it has no scratch
register:
* Steps 1, 2 and 5 (and their QFTs) are J5's own nodes, taken verbatim from the extracted `shaveReadoutRoundTemplate`;
* Steps 3 and 4 are calls to `shave_q_step3` / `shave_q_step4`. These are the W1 gate lists of
  `AF.Quotient.step3` / `step4`, stated once, parametric in `N, d, m` and the visit index.

The W1 templates use only `X`, `CNOT`, `Toffoli`, `adj`, `loop`, `cond` (`lt`/`eq`/`le`/`testBit`) and the opaque `pow`,
`mod` and `log2` that the full document already declares. Every register argument is a *view* of a concrete register:
element `i` of the view `(base, off, M, skip)` is `base[(off + i + [i ≥ skip]) mod M]`. A data view never skips; its
offset is the visit's rotation. The pool view skips the visit's work bit. The views stand in for the list
concatenations of `AF.Quotient.Ops`. Two kinds of fact fix their sizes: `offset`'s CARRY reads only the high half (its
dirty prefix and spare lie inside `xH`), and its incrementer reads `xL` and the pool's head (`p`).

Agreement cells (`Tests/ShaveQuotient.lean`) check the following.
* Every W1 template, instantiated at small widths, equals the `AF.Quotient` list gate by gate.
* The round at a small instance equals J5's certified round outside Steps 3–4, and `toLow (step3 ++ step4)` inside.
-/

namespace Shor
namespace AFSym
namespace Quotient

open IR

def wmod (a b : WExpr) : WExpr := .opaque "mod" [a, b]
def wp (e : WExpr) : WExpr := pow2 e
def wv (s : String) : WExpr := .var s
def r (s : String) : RegExpr := .var s
/-- A single-qubit register argument, read as its qubit. -/
def q1 (s : String) : RegExpr := .qubit (.var s) (wl 0)

def X (a : RegExpr) : Node := .op "X" [a] [] none []
def CX (a b : RegExpr) : Node := .op "CNOT" [a, b] [] none []
def CCX (a b c : RegExpr) : Node := .op "Toffoli" [a, b, c] [] none []
def none' : Node := .seq []

/-- A view: element `i` is `base[(off + i + [i ≥ skip]) mod M]`. -/
structure V where
  base : RegExpr
  off : WExpr
  M : WExpr
  skip : WExpr

def V.q (v : V) (i : WExpr) : RegExpr :=
  .qubit v.base (wmod (.add (.add v.off i) (.min (wl 1) (.sub (.add i (wl 1)) v.skip))) v.M)
/-- The view's parameters inside a template that takes it as `nm`. -/
def V.par (nm : String) : V := ⟨.var nm, wv (nm ++ "_off"), wv (nm ++ "_M"), wv (nm ++ "_s")⟩
def vParams (nm : String) : List String := [nm ++ "_off", nm ++ "_M", nm ++ "_s"]
def V.wargs (v : V) : List WExpr := [v.off, v.M, v.skip]
/-- A non-skipping view shifted by `n` (data views only). -/
def V.drop (v : V) (n : WExpr) : V := { v with off := .add v.off n }
/-- A whole register of width `M`, no skip. -/
def V.whole (base : RegExpr) (M : WExpr) : V := ⟨base, wl 0, M, .add M (wl 1)⟩

/-! ## Multi-controlled X: controls `c0 :: c`, dirty `a` (Barenco 7.2) -/

def mcxT : Template :=
  let k := wv "k"
  let c := V.par "c"
  let a := V.par "a"
  let t := q1 "t"
  let c0 := q1 "c0"
  let top := CCX (c.q (.sub k (wl 2))) (a.q (.sub k (wl 3))) t
  let down := Node.loop "s" (wl 0) (.sub k (wl 3))
    (CCX (c.q (.sub (.sub k (wl 3)) (wv "s"))) (a.q (.sub (.sub k (wl 4)) (wv "s"))) (a.q (.sub (.sub k (wl 3)) (wv "s"))))
  let bottom := CCX c0 (c.q (wl 0)) (a.q (wl 0))
  let up := Node.loop "s" (wl 0) (.sub k (wl 3)) (CCX (c.q (.add (wv "s") (wl 1))) (a.q (wv "s")) (a.q (.add (wv "s") (wl 1))))
  let half := Node.seq [top, down, bottom, up]
  { name := "shave_q_mcx", wParams := ["k"] ++ vParams "c" ++ vParams "a", aParams := [],
    rParams := ["c0", "c", "a", "t"]
    body := .cond (.eq k (wl 2)) (CCX c0 (c.q (wl 0)) t) (.seq [half, half])
    provenance := "Shor.AF.Quotient.mcx" }

def mcxCall (k : WExpr) (c0 : RegExpr) (c a : V) (t : RegExpr) : Node :=
  .call "shave_q_mcx" ([k] ++ c.wargs ++ a.wargs) [] [c0, c.base, a.base, t]

/-! ## The dirty CARRY (HRS) -/

def chainT : Template :=
  let n := wv "n"
  let k := wv "k"
  let a := V.par "a"
  let g := V.par "g"
  let i := WExpr.sub n (wl 2)
  let gj (j : WExpr) : RegExpr := g.q (.sub j (wl 1))
  let pre (j : WExpr) : Node := .cond (.testBit k j) (.seq [CX (a.q j) (gj j), X (a.q j)]) none'
  let post (j : WExpr) : Node := .cond (.testBit k j) (X (a.q j)) none'
  let tofj (j : WExpr) : Node := CCX (gj (.sub j (wl 1))) (a.q j) (gj j)
  let jh := WExpr.sub i (wv "s")
  let jt := WExpr.add (wv "s") (wl 2)
  { name := "shave_q_chain", wParams := ["n", "k"] ++ vParams "a" ++ vParams "g", aParams := [], rParams := ["a", "g"]
    body := .seq [
      .loop "s" (wl 0) (.sub i (wl 1)) (.seq [pre jh, tofj jh]),
      pre (wl 1), .cond (.testBit k (wl 0)) (CCX (a.q (wl 0)) (a.q (wl 1)) (gj (wl 1))) none', post (wl 1),
      .loop "s" (wl 0) (.sub i (wl 1)) (.seq [tofj jt, post jt])]
    provenance := "Shor.AF.Quotient.carryChain" }

/-- `carry a k t dirty ctrl`: `ctl = 1` when the control is set (the register `ctrl` is then read). -/
def carryT : Template :=
  let n := wv "n"
  let k := wv "k"
  let ctl := wv "ctl"
  let a := V.par "a"
  let g := V.par "g"
  let t := q1 "t"
  let c := q1 "ctrl"
  let s0 := g.q (.sub n (wl 2))
  let liftCX (x : RegExpr) : Node := .cond (.eq ctl (wl 1)) (CCX c x t) (CX x t)
  let liftCCX (x y : RegExpr) : Node :=
    .cond (.eq ctl (wl 1)) (.seq [CCX y s0 t, CCX c x s0, CCX y s0 t, CCX c x s0]) (CCX x y t)
  let top := WExpr.sub n (wl 1)
  let pre : Node := .cond (.testBit k top) (.seq [liftCX (a.q top), X (a.q top)]) none'
  let post : Node := .cond (.testBit k top) (X (a.q top)) none'
  let chain : Node := .call "shave_q_chain" ([n, k] ++ a.wargs ++ g.wargs) [] [a.base, g.base]
  let gtop := g.q (.sub n (wl 3))                       -- g (n - 2) = dirty[n - 3]
  { name := "shave_q_carry", wParams := ["n", "k", "ctl"] ++ vParams "a" ++ vParams "g", aParams := [],
    rParams := ["a", "g", "t", "ctrl"]
    body := .cond (.eq n (wl 0)) none'
      (.cond (.eq n (wl 1)) (.cond (.testBit k (wl 0)) (liftCX (a.q (wl 0))) none')
        (.cond (.eq n (wl 2))
          (.seq [pre, .cond (.testBit k (wl 0)) (liftCCX (a.q (wl 0)) (a.q (wl 1))) none', post])
          (.seq [pre, liftCCX gtop (a.q top), chain, liftCCX gtop (a.q top), post, chain])))
    provenance := "Shor.AF.Quotient.carry" }

def carryCall (n k : WExpr) (ctl : ℕ) (a g : V) (t ctrl : RegExpr) : Node :=
  .call "shave_q_carry" ([n, k, wl ctl] ++ a.wargs ++ g.wargs) [] [a.base, g.base, t, ctrl]

def geT : Template :=
  let n := wv "n"
  let C := wv "C"
  let ctl := wv "ctl"
  let a := V.par "a"
  let g := V.par "g"
  { name := "shave_q_ge", wParams := ["n", "C", "ctl"] ++ vParams "a" ++ vParams "g", aParams := [],
    rParams := ["a", "g", "t", "ctrl"]
    body := .cond (.eq C (wl 0)) (.cond (.eq ctl (wl 1)) (CX (q1 "ctrl") (q1 "t")) (X (q1 "t")))
      (.cond (.le (wp n) C) none'
        (.call "shave_q_carry" ([n, .sub (wp n) C, ctl] ++ a.wargs ++ g.wargs) [] [r "a", r "g", r "t", r "ctrl"]))
    provenance := "Shor.AF.Quotient.geConst" }

def geCall (n C : WExpr) (ctl : ℕ) (a g : V) (t ctrl : RegExpr) : Node :=
  .call "shave_q_ge" ([n, C, wl ctl] ++ a.wargs ++ g.wargs) [] [a.base, g.base, t, ctrl]

/-! ## Ancilla-free adder and dirty incrementer, on `a = A[0..nA) ++ [aT]` and `b = [b0] ++ B` -/

def takT : Template :=
  let n := wv "n"
  let nA := wv "nA"
  let Av := V.par "A"
  let Bv := V.par "B"
  let wA (e : WExpr) (k : RegExpr → Node) : Node := .cond (.lt e nA) (k (Av.q e)) (k (q1 "aT"))
  let wB (e : WExpr) (k : RegExpr → Node) : Node := .cond (.eq e (wl 0)) (k (q1 "b0")) (k (Bv.q (.sub e (wl 1))))
  let s := wv "s"
  let i1 := WExpr.add s (wl 1)
  let iD := WExpr.sub (.sub n (wl 2)) s
  let iU := WExpr.sub (.sub n (wl 1)) s
  { name := "shave_q_tak", wParams := ["n", "nA"] ++ vParams "A" ++ vParams "B", aParams := [],
    rParams := ["A", "aT", "b0", "B"]
    body := .cond (.le n (wl 1)) (.cond (.eq n (wl 1)) (wA (wl 0) fun a0 => wB (wl 0) fun b0 => CX a0 b0) none')
      (.seq [
        .loop "s" (wl 0) (.sub n (wl 1)) (wA i1 fun a => wB i1 fun b => CX a b),
        .loop "s" (wl 0) (.sub n (wl 2)) (wA iD fun a => wA (.add iD (wl 1)) fun a' => CX a a'),
        .loop "s" (wl 0) (.sub n (wl 1)) (wA s fun a => wB s fun b => wA i1 fun a' => CCX a b a'),
        .loop "s" (wl 0) (.sub n (wl 1)) (.seq [
          wA iU fun a => wB iU fun b => CX a b,
          wA (.sub iU (wl 1)) fun a => wB (.sub iU (wl 1)) fun b => wA iU fun a' => CCX a b a']),
        .loop "s" (wl 0) (.sub n (wl 2)) (wA i1 fun a => wA (.add i1 (wl 1)) fun a' => CX a a'),
        .loop "s" (wl 0) n (wA s fun a => wB s fun b => CX a b)])
    provenance := "Shor.AF.Quotient.takahashiAdd" }

/-- `increment ([b0] ++ B) (A ++ [aT])`: `x - g, ¬g, x - g, ¬g`. -/
def incT : Template :=
  let n := wv "n"
  let nA := wv "nA"
  let Av := V.par "A"
  let tak : Node := .call "shave_q_tak" ([n, nA] ++ Av.wargs ++ (V.par "B").wargs) [] [r "A", r "aT", r "b0", r "B"]
  let flip : Node := .loop "s" (wl 0) n (.cond (.lt (wv "s") nA) (X (Av.q (wv "s"))) (X (q1 "aT")))
  { name := "shave_q_inc", wParams := ["n", "nA"] ++ vParams "A" ++ vParams "B", aParams := [],
    rParams := ["A", "aT", "b0", "B"]
    body := .cond (.le n (wl 1)) (.cond (.eq n (wl 1)) (X (q1 "b0")) none')
      (.seq [.adj tak, flip, .adj tak, flip])
    provenance := "Shor.AF.Quotient.increment" }

/-! ## The controlled offset (HRS Fig. 5): `x` a data view, `g` the dirty carry bit, `p` the pool's head -/

def offT : Template :=
  let n := wv "n"
  let c := wmod (wv "c") (wp n)
  let ctl := wv "ctl"
  let x := V.par "x"
  let g := q1 "g"
  let L := WExpr.div (.add n (wl 1)) (wl 2)
  let nH := WExpr.sub n L
  let cL := wmod c (wp L)
  let cH := WExpr.div c (wp L)
  let xH := x.drop L
  let cc : Node := .loop "s" (wl 0) nH (CX g (xH.q (wv "s")))
  let incG : Node := .seq [
    .call "shave_q_inc" ([.add nH (wl 1), L] ++ x.wargs ++ xH.wargs) [] [x.base, q1 "p", g, xH.base], X g]
  let toggle : Node := .call "shave_q_carry" ([L, cL, ctl] ++ x.wargs ++ xH.wargs) [] [x.base, xH.base, g, q1 "ctrl"]
  { name := "shave_q_offset", wParams := ["n", "c", "ctl"] ++ vParams "x", aParams := [],
    rParams := ["x", "g", "p", "ctrl"]
    body := .cond (.eq c (wl 0)) none'
      (.cond (.eq n (wl 1)) (.cond (.eq ctl (wl 1)) (CX (q1 "ctrl") (x.q (wl 0))) (X (x.q (wl 0))))
        (.seq [
          .cond (.eq cL (wl 0)) none' (.seq [cc, .adj incG, toggle, incG, toggle, cc]),
          .call "shave_q_offset" ([L, cL, ctl] ++ x.wargs) [] [x.base, g, xH.q (wl 0), q1 "ctrl"],
          .call "shave_q_offset" ([nH, cH, ctl] ++ xH.wargs) [] [xH.base, g, x.q (wl 0), q1 "ctrl"]]))
    provenance := "Shor.AF.Quotient.offset" }

def offCall (n c : WExpr) (ctl : ℕ) (x : V) (g p ctrl : RegExpr) : Node :=
  .call "shave_q_offset" ([n, c, wl ctl] ++ x.wargs) [] [x.base, g, p, ctrl]

/-! ## The first-difference transposition (pivot found by a guarded recursion on the bit position) -/

def fdAtT : Template :=
  let code := wv "code"
  let piv := wv "pivot"
  let ib := wv "ib"
  let pool := V.par "pool"
  let idx (e : WExpr) : RegExpr := .qubit (r "idx") e
  let p := wv "p"
  let turn : Node := .loop "p" (wl 0) ib (.cond (.testBit code p) (.cond (.eq p piv) none' (CX (idx piv) (idx p))) none')
  let mism : Node := CX (q1 "q") (q1 "wbit")
  let flips1 : Node := .loop "p" (wl 0) ib (.cond (.eq p piv) none' (X (idx p)))
  let flips2 : Node := .loop "p" (wl 0) ib (.cond (.testBit code p) none' (X (idx p)))
  let restSkip : V := ⟨r "idx", wl 0, ib, piv⟩
  let rest : V := V.whole (r "idx") ib
  { name := "shave_q_fd_at", wParams := ["code", "pivot", "ib"] ++ vParams "pool", aParams := [],
    rParams := ["idx", "greater", "wbit", "q", "pool"]
    body := .seq [mism, turn, flips1, mcxCall ib (q1 "wbit") restSkip pool (idx piv), flips1, turn, mism,
      flips2, mcxCall (.add ib (wl 1)) (q1 "wbit") rest pool (q1 "greater"), flips2]
    provenance := "Shor.AF.Quotient.firstDiff" }

def fdT : Template :=
  let code := wv "code"
  let p := wv "p"
  let ib := wv "ib"
  let pool := V.par "pool"
  let regs := [r "idx", r "greater", r "wbit", r "q", r "pool"]
  { name := "shave_q_fd", wParams := ["code", "p", "ib"] ++ vParams "pool", aParams := [],
    rParams := ["idx", "greater", "wbit", "q", "pool"]
    body := .cond (.lt p ib)
      (.cond (.testBit code p) (.call "shave_q_fd_at" ([code, p, ib] ++ pool.wargs) [] regs)
        (.call "shave_q_fd" ([code, .add p (wl 1), ib] ++ pool.wargs) [] regs))
      none'
    provenance := "Shor.AF.Quotient.lowBit" }

/-! ## The stream -/

def visitT : Template :=
  let N := wv "N"
  let d := wv "d"
  let m := wv "m"
  let j := wv "j"
  let shift := wmod (.add j (wl 1)) d
  let offr := wmod (.sub d shift) d
  let hi : V := ⟨r "d", .add offr (wl 1), d, .add d (wl 1)⟩
  let qb : RegExpr := .qubit (r "d") (wmod offr d)
  let jw := WExpr.sub (.sub m (wl 1)) j
  let wbit : RegExpr := .qubit (r "w") jw
  let pool : V := ⟨r "w", wl 0, m, jw⟩
  let half := WExpr.div (.add N (wl 1)) (wl 2)
  let P := wp (.sub d (wl 1))
  let negHalf := wmod (.sub P (wmod half P)) P
  { name := "shave_q_visit", wParams := ["N", "d", "m", "j", "ib"], aParams := [],
    rParams := ["d", "w", "idx", "greater"]
    body := .seq [
      geCall (.sub d (wl 1)) half 0 hi pool qb qb,
      offCall (.sub d (wl 1)) negHalf 1 hi (pool.q (wl 0)) (pool.q (wl 1)) qb,
      .call "shave_q_fd" ([.add j (wl 1), wl 0, wv "ib"] ++ pool.wargs) [] [r "idx", r "greater", wbit, qb, pool.base]]
    provenance := "Shor.AF.Quotient.visit" }

def step3T : Template :=
  let N := wv "N"
  let d := wv "d"
  let m := wv "m"
  let data := V.whole (r "d") d
  let work := V.whole (r "w") m
  let P := wp d
  { name := "shave_q_step3", wParams := ["N", "d", "m"], aParams := [], rParams := ["d", "w", "flag"]
    body := .seq [geCall d N 0 data work (q1 "flag") (q1 "flag"),
      offCall d (wmod (.sub P (wmod N P)) P) 1 data (work.q (wl 0)) (work.q (wl 1)) (q1 "flag")]
    provenance := "Shor.AF.Quotient.step3" }

def ibOf (m : WExpr) : WExpr := .add (.opaque "log2" [m]) (wl 1)

def step4T : Template :=
  let N := wv "N"
  let d := wv "d"
  let m := wv "m"
  let data := V.whole (r "d") d
  let work := V.whole (r "w") m
  let vops : Node := .seq [geCall d N 0 data work (q1 "valid") (q1 "valid"), X (q1 "valid")]
  let visit (j : WExpr) : Node := .call "shave_q_visit" [N, d, m, j, ibOf m] [] [r "d", r "w", r "idx", q1 "greater"]
  { name := "shave_q_step4", wParams := ["N", "d", "m"], aParams := [],
    rParams := ["d", "w", "flag", "valid", "greater", "idx"]
    body := .seq [vops, .loop "j" (wl 0) m (visit (wv "j")), CCX (q1 "valid") (q1 "greater") (q1 "flag"),
      .loop "s" (wl 0) m (.adj (visit (.sub (.sub m (wl 1)) (wv "s")))), .adj vops]
    provenance := "Shor.AF.Quotient.step4" }

def templates : List Template :=
  [mcxT, chainT, carryT, geT, takT, incT, offT, fdAtT, fdT, visitT, step3T, step4T]

/-! ## The round: J5's `shave_readout_round` with Steps 3 and 4 replaced -/

/-- J5's round body is `U1 ;; (U2 ;; (U3 ;; (U4 ;; U5)))` (`CmodMulInPlaceCore`, right-associated); the cells check
that the extracted template has this shape. -/
def splitRound : Node → Option (Node × Node × Node × Node × Node)
  | .seq [u1, .seq [u2, .seq [u3, .seq [u4, u5]]]] => some (u1, u2, u3, u4, u5)
  | _ => none

def dataCarry : RegExpr := .grow (r "y") (wl 1)

/-- An empty register beside `x` with reserve `x`: `zeroExtend` / `zeroDealloc` of it are the identity and mark `x`
live, then released, for the peak walk (`AF.KickLower.windowReg`, BUILD_SCOPE §1b's window rule). -/
def windowOf (x : RegExpr) : RegExpr := .ext (.activeSlice x (wl 0) (wl 0)) x

/-- Step 4 inside the windows of its clean qubits `valid`, `greater`, `index` (live only while Step 4 runs;
`AF.Quotient.w1Low`, `KickLower.inWindow`). -/
def step4Windowed (s4 : Node) (ib : WExpr) : Node :=
  .seq [.op "zeroExtend" [windowOf (r "valid")] [wl 1] none [],
        .op "zeroExtend" [windowOf (r "greater")] [wl 1] none [],
        .op "zeroExtend" [windowOf (r "index")] [ib] none [],
        s4,
        .op "zeroDealloc" [windowOf (r "index")] [ib] none [],
        .op "zeroDealloc" [windowOf (r "greater")] [wl 1] none [],
        .op "zeroDealloc" [windowOf (r "valid")] [wl 1] none []]

/-- The quotient round, or `none` if J5's round does not have the five-step shape. -/
def roundT? : Option Template := do
  let (u1, u2, _, _, u5) ← splitRound shaveReadoutRoundTemplate.body
  let d := WExpr.add (wv "yW") (wl 1)
  let m := wv "workW"
  pure { name := "shave_quotient_readout_round"
         wParams := ["a", "N", "rounds", "j", "yW", "yCap", "workW", "workCap"], aParams := []
         rParams := ["ctrl", "y", "work", "flag", "valid", "greater", "index"]
         body := .seq [u1, u2,
           .call "shave_q_step3" [wv "N", d, m] [] [dataCarry, r "work", r "flag"],
           step4Windowed (.call "shave_q_step4" [wv "N", d, m] [] [dataCarry, r "work", r "flag", r "valid", r "greater", r "index"])
             (ibOf m),
           u5]
         provenance := "J5 shave_readout_round (ReferenceAF.mapUnitary (AF.fullBoardAF 1)) with Steps 3-4 = AF.Quotient.step3 / step4 (W1)" }

/-- **The quotient-stream `shave_ir`** of `P`: the AF phase-product, QFT and square+strip templates, the W1 templates,
and the round (entry). There is no `shave_shor`: a quotient-stream profile is priced on the semiclassical readout only. -/
def quotientDoc (P : ShorLoweringPolicy) : IR.Doc :=
  { templates := (doc P).templates ++ (roundT?.toList) ++ templates
    opaqueFns := (fullDoc P).opaqueFns
    entry := "shave_quotient_readout_round" }

end Quotient
end AFSym
end Shor
