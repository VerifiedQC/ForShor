import ForShor.Emit.Tests.ShaveQuotientCircuit
import ForShor.Emit.Reflect.AFQuotientKick
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The quotient board's qubit figures: the circuit's peak walk, and the kick labels at 2048 (lane Q, P-Q4 / P-Q5)

**The windows (small instances, `QubitCount.peak` of the Lean circuits).**
* Plain board: the peak is the base {control, dataCarry, work, flag} plus Step 4's window `2 + indexWidth w`. W1's
  clean qubits are live only inside Step 4 (`w1Low`'s windows). Without the windows they stay live after the first
  Step 4, and the peak rises (negative control).
* Kick form (catalytic data and work families, AF-B2r): base ∪ catalyst, plus `max(2 + indexWidth w, 2 + (W − 2))`, at
  a gradient below Step 4's window (W = 4) and above it (W = 8). This is the law `kickQ2048` states at 2048.
* The kick circuit never touches the transient's host (scratch[0]): no kicked site is controlled.

**The kick labels at 2048** (`AF.Quotient.Kick.choose`, `AfPp2048`; lane K's `chooseB2r` over the kicked twiddles at
the full board's B2 share): `quotient-catalytic` and `quotient-step2-fallback` (data and work kicked) W = 46, Q = 4,490;
`quotient-banded-data-catalytic-work` and `quotient-fallback-data-catalytic-work` (work kicked) W = 45, Q = 4,488.
Strict + 1. The printed `qubit_label` carries Q, and so does `shave_kick_full_board`.
-/

namespace Shor.Emit.Tests.ShaveQuotientKick

open Shor AF.Quotient PhaseProductLowerer Shor.Emit.Tests Shor.Emit.Tests.ShaveQuotientCircuit

def RLs := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved smallPolicy) smallInst 2
def ctl : ℕ := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved smallPolicy) smallInst 2
def base : Finset ℕ := quotientBaseSet ctl RLs.data RLs.work RLs.flag
def ib : ℕ := indexWidth RLs.work.width
def negM : NegationMethod := (ofPolicyShaved smallPolicy).policy.negation

/-- The first round's multiplier (Steps 1–5), walked from the base: each round's peak is the same, and Step 5's
transforms (2 extension bits) follow Step 4 within the round, so a W1 qubit left live by Step 4 shows here. -/
def round1 (g : MLowGate) : LowGate := (roundsOf g).headD .id

def plainPeak : ℕ := (round1 (quotientSemiclassical smallPolicy smallInst 2 F)).peakQubitsFor negM base

/-- W1 without its windows (the negative control). -/
def unwindowedPeak : ℕ :=
  let d := (RLs.data.grow 1).active.qubits
  let w := RLs.work.active.qubits
  let ibw := indexWidth w.length
  (round1 (qSurgery (.seq (toLow (AF.Quotient.step3 smallInst.N d w RLs.flag))
      (toLow (AF.Quotient.step4 smallInst.N d w RLs.flag F (F + 1) ((List.range ibw).map (· + (F + 2))))))
    (ReferenceAF.j5Semiclassical smallPolicy smallInst 2))).peakQubitsFor negM base

-- (base 16, index 4): the plain round peaks at 16 + 6 = 22; without the windows at 24
#guard let p := plainPeak; let u := unwindowedPeak; p == base.card + max (2 + ib) 2 && u > p

/-! ## Kick form -/

def b2r : AF.KickLower.KScopes := fun s => match s with
  | .qftData | .qftWork => some (.b2r 0)
  | _ => none

def pW (W : ℕ) : AF.KickLower.KParams := { W := W, g := 0 }
def lay (W : ℕ) : AF.KickLower.KLayout := (AF.KickBoards.j5Run b2r (pW W) RLs).lay
def kround (W : ℕ) : LowGate := round1 (quotientSemiclassicalK smallPolicy b2r (pW W) smallInst 2 F)

#guard [4, 8].all fun W => (lay W).cat.width == W && (lay W).car.width == W - 2 &&
  (lay W).t == AF.KickBoards.scratchHost RLs
-- W = 4 (Step 4's window is the larger: 16 + 4 + 6 = 26) and W = 8 (the kicked twiddle's: 16 + 8 + 8 = 32); the
-- transient's host (scratch[0]) is named by no gate
#guard [4, 8].all fun W =>
  let u := kround W
  u.peakQubitsFor negM (base ∪ regQubitSet (lay W).cat) == base.card + W + max (2 + ib) (2 + (W - 2)) &&
    decide ((lay W).t ∉ LowGate.usedQubits u)

/-! ## 2048: the four labels -/

def P2048 : ShorLoweringPolicy := PolicySubmission.Policies.AfPp2048.policy.policy

def qk (d : FullRunDesign) : Option AF.Quotient.Kick.QKick :=
  AF.Quotient.Kick.choose P2048 .bands .rossSelinger .defaultLeaf d

/-- The four profiles' gradients and Q (lane K's rule; the same choice and the same kicked-site census as the
submissions' independent port, `lanes/Q/src/qs_kick.py` over `shave_kick.board_census`). -/
def expected : List (FullRunDesign × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(.quotientCatalytic, 46, 4, 19, 1247599080, 4490), (.quotientBandedDataCatalyticWork, 45, 4, 19, 600761070, 4488),
   (.quotientFallbackDataCatalyticWork, 45, 4, 19, 600761070, 4488), (.quotientStep2Fallback, 46, 4, 19, 1247599080, 4490)]

#guard expected.all fun (d, W, g, ms, S, Q) =>
  ((qk d).map fun k => (k.p.W, k.p.g, k.mstar, k.census.site, k.Q)) == some (W, g, ms, S, Q)
#guard expected.all fun (_, W, _, _, _, Q) => kickQ2048 W == Q
#guard kickQ2048 45 = 4488 && kickQ2048 13 = 4398 + 13 + 14
#guard (qk .quotientExact).isNone
-- the banded data family is claimed first: a smaller share
#guard ((qk .quotientBandedDataCatalyticWork).map (·.claimed)) == some (1 / 4000) &&
  ((qk .quotientCatalytic).map (·.claimed)) == some 0
-- only the catalytic families' transforms are kicked
#guard ((qk .quotientCatalytic).map (·.widths)) == some [2049, 2347] &&
  ((qk .quotientBandedDataCatalyticWork).map (·.widths)) == some [2347]
-- a kick leaf beside a quotient-stream profile is printed (P-Q5s; its figures are `ShaveQuotientKickSteps`'s)
#guard (AF.Quotient.Kick.refusal? P2048 .bands .rossSelinger .uniform .quotientCatalytic).isNone
#guard (AF.Quotient.Kick.refusal? P2048 .bands .rossSelinger .defaultLeaf .quotientCatalytic).isNone

/-! ## The printed label -/

def qdoc (d : FullRunDesign) : Lean.Json :=
  AF.Quotient.Kick.attest P2048 .bands false .rossSelinger .defaultLeaf d (AFSym.synthesisOf .defaultLeaf d)
    (AFSym.scopedMeasured d)
    (AF.KickDoc.attestKick P2048 .bands "pp" "quotient-semiclassical" .rossSelinger .defaultLeaf d
      (Lean.Json.mkObj [("qubit_label", Lean.Json.mkObj [("qubits", Lean.toJson (4412 : ℕ))])]))

def qubits (j : Lean.Json) (k : String) : Option ℕ :=
  (j.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? ℕ k).toOption

#guard expected.all fun (d, _, _, _, _, Q) => qubits (qdoc d) "qubits" == some Q && qubits (qdoc d) "qubits_strict" == some (Q + 1)
#guard expected.all fun (d, _, _, _, _, Q) =>
  (((qdoc d).getObjVal? "shave_kick_full_board").toOption.bind fun b =>
    (b.getObjVal? "qubits").toOption.bind fun q => (q.getObjValAs? ℕ "Q").toOption) == some Q
-- the quotient-exact document keeps 4,412
#guard qubits (qdoc .quotientExact) "qubits" == some 4412

end Shor.Emit.Tests.ShaveQuotientKick
