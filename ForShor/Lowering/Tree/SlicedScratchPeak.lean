import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.SeqAdjRepeat

/-!
# The joint workspace of a sliced add and a scratch negation
(`node_sound_sliced_scratch_peak`)

A sliced adder followed by a scratch negation, composed by `conn_seq`
(`Connector/SeqAdjRepeat.lean:56`), whose peak is the max of the parts' peaks —
never their sum — unless the two workspaces are live at the same time, in which
case they add.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The sliced adder's carry workspace, as a parameter named after the Rust
function `sliced_carry_peak`. -/
structure SlicedCarryPeak where
  slicedCarryPeak : ℕ → ℕ → ℕ
  mono : ∀ w s w' s', w ≤ w' → s' ≤ s → slicedCarryPeak w s ≤ slicedCarryPeak w' s'

/-- The joint peak law of the two parts. -/
def slicedScratchPeak (S : SlicedCarryPeak) (width shift : ℕ) (liveTogether : Bool) : ℕ :=
  if liveTogether then
    S.slicedCarryPeak width shift + Shor.negationScratch .scratch width
  else
    max (S.slicedCarryPeak width shift) (Shor.negationScratch .scratch width)

/-- The sequential composition contract of `addC` followed by `negC`. -/
def slicedScratchSeqContract (E : CostEnv) (addC negC : CoreContract) : CoreContract where
  den := .seq addC.den negC.den
  inLive := addC.inLive
  outLive := negC.outLive
  clean := addC.clean && negC.clean
  coherent := addC.coherent && negC.coherent
  adjointable := addC.adjointable && negC.adjointable
  peak := fun L => MLowGate.peakQubitsFor E.negation (.seq addC.den negC.den) L
  toffoli := addC.toffoli + negC.toffoli
  andCount := addC.andCount + negC.andCount
  rotations := addC.rotations + negC.rotations
  tExact := addC.tExact + negC.tExact
  err := addC.err ++ negC.err

/-- `slicedScratchSeqContract` honours its construction whenever `addC` and `negC`
do and chain live sets. -/
theorem honours_slicedScratchSeqContract (E : CostEnv) (addC negC : CoreContract)
    (hadd : Honours E addC) (hneg : Honours E negC)
    (hchain : addC.outLive = negC.inLive) :
    Honours E (slicedScratchSeqContract E addC negC) := by
  have hafter : MLowGate.after addC.den addC.inLive = negC.inLive :=
    hadd.live_out.trans hchain
  have hseq := conn_seq hadd.cost_exact (hafter.symm ▸ hneg.cost_exact)
  refine
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := hseq.toffoli_eq
          texact_eq := hseq.texact_eq
          err_sound := hseq.err_sound }
      peak_def := fun _ => rfl
      live_out := by
        show MLowGate.after negC.den (MLowGate.after addC.den addC.inLive) = negC.outLive
        rw [hafter, hneg.live_out]
      coherent_spec := by
        intro hcoh
        simp only [slicedScratchSeqContract, Bool.and_eq_true] at hcoh
        show (coherentM addC.den && coherentM negC.den) = true
        rw [hadd.coherent_spec hcoh.1, hneg.coherent_spec hcoh.2]
        rfl
      adjointable_spec := by
        intro hadj
        simp only [slicedScratchSeqContract, Bool.and_eq_true] at hadj
        obtain ⟨hc1, ha1⟩ := hadd.adjointable_spec hadj.1
        obtain ⟨hc2, ha2⟩ := hneg.adjointable_spec hadj.2
        obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp ha1
        obtain ⟨g2, hg2⟩ := Option.isSome_iff_exists.mp ha2
        refine ⟨by show (addC.coherent && negC.coherent) = true; rw [hc1, hc2]; rfl, ?_⟩
        show (adjM (.seq addC.den negC.den)).isSome = true
        unfold adjM
        rw [hg1, hg2]
        rfl
      clean_spec := by
        intro hcl
        simp only [slicedScratchSeqContract, Bool.and_eq_true] at hcl
        show negC.outLive = addC.inLive
        rw [hneg.clean_spec hcl.2, ← hchain, hadd.clean_spec hcl.1]
      wf_den := by
        show wfM addC.den addC.inLive ∧ wfM negC.den (MLowGate.after addC.den addC.inLive)
        rw [hafter]
        exact ⟨hadd.wf_den, hneg.wf_den⟩ }

set_option linter.unusedVariables false in
/-- **`node_sound_sliced_scratch_peak`.** For every width in range, the sliced add
followed by the scratch negation is the circuit the two parts compose to; its
`tExact` and Toffoli are the sum of the parts' (the joint law changes neither);
its peak is `slicedScratchPeak` (both for `liveTogether = false` and `liveTogether = true`);
it carries no error item when both parts are exact; and it is `TreeNodeReady`. -/
theorem node_sound_sliced_scratch_peak
    (E : CostEnv) (S : SlicedCarryPeak)
    (n : ℕ) (hn : inRange n) (width shift : ℕ) (liveTogether : Bool)
    (hwidth : width ≤ n)
    (hneg : E.negation = .scratch)
    (addC negC c : CoreContract) (R : Receipt)
    (haddSound : Honours E addC) (hnegSound : Honours E negC)
    (haddClean : addC.clean = true) (hnegClean : negC.clean = true)
    (hchain : addC.outLive = negC.inLive)
    (hc : Honours E c)
    (hden : c.den = .seq addC.den negC.den)
    (hlive : c.inLive = addC.inLive)
    (hclean : c.clean = true)
    (haddErr : addC.err = []) (hnegErr : negC.err = []) (hcErr : c.err = [])
    (hpeakLaw : c.peak c.inLive = c.inLive.card + slicedScratchPeak S width shift liveTogether)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = addC.toffoli + negC.toffoli ∧
      R.tExact = addC.tExact + negC.tExact ∧
      R.peakQubits = c.inLive.card + slicedScratchPeak S width shift liveTogether ∧
      R.errorItems = [] := by
  have hafter : MLowGate.after addC.den addC.inLive = negC.inLive :=
    haddSound.live_out.trans hchain
  have hseq := conn_seq haddSound.cost_exact (hafter.symm ▸ hnegSound.cost_exact)
  have hcsat : Sat E addC.inLive c.cost (.seq addC.den negC.den) := by
    rw [← hlive, ← hden]; exact hc.cost_exact
  have htof : c.toffoli = addC.toffoli + negC.toffoli := by
    have h1 := hcsat.toffoli_eq
    have h2 := hseq.toffoli_eq
    simp only [CoreContract.cost, Cost.seq] at h1 h2
    exact h1.trans h2.symm
  have htex : c.tExact = addC.tExact + negC.tExact := by
    have h1 := hcsat.texact_eq
    have h2 := hseq.texact_eq
    simp only [CoreContract.cost, Cost.seq] at h1 h2
    rw [htof] at h1
    exact h1.trans h2.symm
  exact ⟨hc, ⟨hc, hclean, hc.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans htof,
    hR.tExact_eq.symm.trans htex,
    hR.peak_eq.symm.trans hpeakLaw,
    hR.err_eq.symm.trans hcErr⟩

/-- When `liveTogether = false` and `addC` returns its live set clean, the sequential
peak `max (addC.peak addC.inLive) (negC.peak negC.inLive)` equals
`addC.inLive.card + slicedScratchPeak S width shift false`. -/
theorem slicedScratchPeak_of_disjoint_lifetimes
    (E : CostEnv) (S : SlicedCarryPeak) (width shift : ℕ)
    (addC negC : CoreContract)
    (haddSound : Honours E addC) (haddClean : addC.clean = true)
    (hchain : addC.outLive = negC.inLive)
    (hcarry : addC.peak addC.inLive = addC.inLive.card + S.slicedCarryPeak width shift)
    (hscratch : negC.peak negC.inLive =
      negC.inLive.card + Shor.negationScratch .scratch width) :
    max (addC.peak addC.inLive) (negC.peak negC.inLive) =
      addC.inLive.card + slicedScratchPeak S width shift false := by
  have hcard : negC.inLive = addC.inLive :=
    hchain.symm.trans (haddSound.clean_spec haddClean)
  rw [hcarry, hscratch, hcard, slicedScratchPeak]
  simp [Nat.add_max_add_left]

end ForShor.Lowering.Tree
