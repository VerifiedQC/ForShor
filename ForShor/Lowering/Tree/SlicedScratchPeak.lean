import ForShor.Lowering.Tree.Receipt

/-!
# The joint workspace of a sliced add and a scratch negation
(`node_sound_sliced_scratch_peak`)

A sliced adder followed by a scratch negation, composed by `conn_seq`
(`Connector/SeqAdjRepeat.lean:56`), whose peak is the max of the parts' peaks —
never their sum — unless the two workspaces are live at the same time, in which
case they add.

The peak law:

```
if live_together then sliced_carry_peak + width + 1
                 else max sliced_carry_peak (width + 1)
```

`width + 1` is the library's own charge for a scratch negation of a `width`-bit
register (`Shor.negationScratch .scratch width`,
`Implementation/QubitCount/Statement.lean`): the constant-one register and the
Cuccaro carry. `sliced_carry_peak` is a **parameter** named after the Rust
function, with its law as a hypothesis — not an axiom.

Compatibility: both parts are `clean`, the precondition `conn_seq` needs for the
chaining, so the joint node also meets `conn_repeat` and `conn_tree_node`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The sliced adder's carry workspace, as a parameter named after the Rust
function `sliced_carry_peak`. -/
structure SlicedCarryPeak where
  slicedCarryPeak : ℕ → ℕ → ℕ
  /-- No slice is charged below the unsliced add's own carries. -/
  mono : ∀ w s w' s', w ≤ w' → s' ≤ s → slicedCarryPeak w s ≤ slicedCarryPeak w' s'

/-- The joint peak law of the two parts. -/
def slicedScratchPeak (S : SlicedCarryPeak) (width shift : ℕ) (liveTogether : Bool) : ℕ :=
  if liveTogether then
    S.slicedCarryPeak width shift + Shor.negationScratch .scratch width
  else
    max (S.slicedCarryPeak width shift) (Shor.negationScratch .scratch width)

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_sliced_scratch_peak`.** For every width in range, the sliced add
followed by the scratch negation is the circuit the two parts compose to; its
`tExact` and Toffoli are the sum of the parts' (the joint law changes neither);
its peak is `slicedScratchPeak`; it carries no error item; and it is
`TreeNodeReady`. -/
theorem node_sound_sliced_scratch_peak
    (E : CostEnv) (S : SlicedCarryPeak)
    (n : ℕ) (hn : inRange n) (width shift : ℕ) (liveTogether : Bool)
    (hwidth : width ≤ n)
    (hneg : E.negation = .scratch)
    (addC negC c : CoreContract) (R : Receipt)
    (haddSound : Honours E addC) (hnegSound : Honours E negC)
    (haddClean : addC.clean = true) (hnegClean : negC.clean = true)
    (hchain : addC.outLive = negC.inLive)
    (hden : c.den = .seq addC.den negC.den)
    (hlive : c.inLive = addC.inLive)
    (hclean : c.clean = true)
    -- the two parts' workspaces, and whether they are live at the same time
    (hjoint : c.peak c.inLive = max (addC.peak addC.inLive) (negC.peak negC.inLive))
    (hcarry : addC.peak addC.inLive = addC.inLive.card + S.slicedCarryPeak width shift)
    (hscratch : negC.peak negC.inLive =
      negC.inLive.card + Shor.negationScratch .scratch width)
    (hsame : liveTogether = false)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = addC.toffoli + negC.toffoli ∧
      R.tExact = addC.tExact + negC.tExact ∧
      R.peakQubits = c.inLive.card + slicedScratchPeak S width shift liveTogether ∧
      R.errorItems = [] := by
  sorry

end ForShor.Lowering.Tree
