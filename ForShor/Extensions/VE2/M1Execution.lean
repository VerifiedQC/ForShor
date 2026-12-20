import ForShor.Extensions.VE2.M1RawErase
import ForShor.Extensions.VE2.IFParity
import ForShor.Extensions.VE2.NativeInitializer

/-! Change the first and last native components together. The comparison cut
is immediately before erase, on the actual synthesized, padded execution. -/
namespace Shor.VE2.Native.M1
open W1.Lookup Words

variable (R : RunLayout)

/-- Bind the lookup supplier to the same split, lease, word width and table. -/
def lowLookup (i c : ℕ) : NProg :=
  let anc := R.hp.take (c - R.k - 1)
  let lo := R.Alo c
  selectN (R.Ahi c) R.bank anc (2 ^ lo.width) R.W (R.T i) ++
    (IFLookup.schedule lo.width).flatMap fun p =>
      cswapRegN (qAt lo p.bit) (QROAM.word R.bank R.W p.left)
        (QROAM.word R.bank R.W p.right) (qAt anc 0)

def lowBank (i : ℕ) : ℕ → ℕ := IFLookup.B R.k R.W (R.T i)

def lowErase (i c : ℕ) : NProg :=
  eraseN (R.A c) R.bank (R.eOh c) (R.eAnc c) (lowBank R i) (R.oErase i)

/-- Components 1 through 9 include the original three charged sites, four
QFTs, U3 and padded U4. Readout and both Hadamard lists are inherited. -/
def lowWindow (i : ℕ) : NWindow :=
  let c := R.sched.getD i 0
  { R.window i with comps := [.native (lowLookup R i c) R.iface] ++
      ((R.comps i c).drop 1).take 9 ++ [.native (lowErase R i c) R.iface] }

def lowRun : NRun :=
  { R.run with windows := (List.range R.sched.length).map (lowWindow R) }

/-- Physical initializer and physical bank, before guard-log compression. -/
def padded : MLowGateX :=
  let g := substitutePrep (lowRun R).prep
  .seq (.unitary g) (.seq R.dataX.toX (.seq (lowRun R).pulseBody (.unitary (LowGate.adj g))))

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

noncomputable def entry (b : qs.Basis) : MState qs :=
  R.dataX.toX.eval ((MLowGateX.unitary (substitutePrep R.run.prep)).eval
    (MState.init (qs.ket (flipB (qs := qs) (qAt R.data 0) b))))

noncomputable def incoming (b : qs.Basis) (i : ℕ) : MState qs :=
  ((List.range i).map R.window).foldl (fun ψ w => w.pulseX.eval ψ) (entry R b)

noncomputable def beforeErase (w : NWindow) (ψ : MState qs) : MState qs :=
  (w.comps.take 10).foldl (fun φ c => c.toX.eval φ) (w.pre.toX.eval ψ)

variable {R} {η : ℝ} {S : ℕ → Setup η} {b : qs.Basis}

theorem lowBank_fits_on (h : R.PulseLink S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ) :
    lowBank R i v < 2 ^ (S i).bank.width := by
  have w := h.link.window i hi
  rw [lowBank, w.word, w.table, w.split, (S i).bank_width]
  exact IFLookup.B_lt _ _ _ (fun j => (S i).w.Tj_ASize j) v

theorem lowBank_fits (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ) :
    lowBank R i v < 2 ^ (S i).bank.width := lowBank_fits_on h.pulseLink hi v

theorem lowBank_angle_on (h : R.PulseLink S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ) :
    lowBank R i v % 2 ^ R.W = R.B i v % 2 ^ R.W := by
  have w := h.link.window i hi
  unfold lowBank RunLayout.B
  rw [w.word, w.table]
  exact IFLookup.same_word0 _ _ _ (fun j => (S i).w.Tj_ASize j) v

theorem lowBank_angle (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ) :
    lowBank R i v % 2 ^ R.W = R.B i v % 2 ^ R.W := lowBank_angle_on h.pulseLink hi v

theorem source_parity_on (h : R.PulseLink S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ)
    (z : Record) (hz : z.length = R.bank.width) :
    dotParity (PhysicalErase.logical R.W z) (lowBank R i v) =
      PhysicalErase.sourceParity R.k R.W (R.T i) v z := by
  have w := h.link.window i hi
  refine PhysicalErase.parity _ _ _ ?_ v z ?_
  · rw [w.word, w.table]
    exact fun j => (S i).w.Tj_ASize j
  · rw [hz, w.bank, (S i).bank_width, w.split, w.word]

theorem source_parity (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (v : ℕ)
    (z : Record) (hz : z.length = R.bank.width) :
    dotParity (PhysicalErase.logical R.W z) (lowBank R i v) =
      PhysicalErase.sourceParity R.k R.W (R.T i) v z := source_parity_on h.pulseLink hi v z hz

/-- The obligations at the live cut do not quantify over an ideal gradient,
an ideal data state, or the outcome of the erase. -/
structure AtErase (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics)
    [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (b : qs.Basis) (i : ℕ) : Prop where
  physical : ∀ x : Record, x.length ≠ R.oErase i →
    beforeErase (lowWindow R i) (incoming R b i) x = 0
  reference : ∀ x : Record, x.length ≠ R.oErase i →
    beforeErase (R.window i) (incoming R b i) x = 0
  tag : ∀ x : Record, x.length = R.oErase i →
    beforeErase (lowWindow R i) (incoming R b i) x =
      qs.eval (PhysicalErase.retag (S i) (lowBank R i)) (beforeErase (R.window i) (incoming R b i) x)
  clean : ∀ x, CleanClosure (fun z => (S i).sf_P qs z ∧
    RegEncoding.toNat (R.eOh (R.sched.getD i 0)) z = 0 ∧
    RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) z = 0) (beforeErase (R.window i) (incoming R b i) x)

theorem fold_body (r : NRun) (ψ : MState qs) :
    r.pulseBody.eval ψ = r.windows.foldl (fun χ w => w.pulseX.eval χ) ψ := by
  unfold NRun.pulseBody
  induction r.windows generalizing ψ with
  | nil => exact funext fun x => LowerGateClass.evalL_id (ψ x)
  | cons w ws ih => exact ih (w.pulseX.eval ψ)

variable [GateSemanticsFacts qs]

theorem window_eq_on (h : R.PulseLink S) {i : ℕ} (hi : i < R.sched.length)
    (cut : AtErase R S qs b i) :
    (lowWindow R i).pulseX.eval (incoming R b i) = (R.window i).pulseX.eval (incoming R b i) := by
  have st := h.staticAt hi
  have e := erase_raw st (lowBank R i) (lowBank_fits_on h hi) (R.oErase i) _ _
    cut.physical cut.reference cut.tag cut.clean
  let c := R.sched.getD i 0
  have ee : (lowErase R i c).toX.eval (beforeErase (lowWindow R i) (incoming R b i)) =
      (R.eraseP i c).toX.eval (beforeErase (R.window i) (incoming R b i)) := by
    unfold lowErase RunLayout.eraseP
    dsimp only [c]
    rw [st.hA, st.hbank, st.hB]
    exact e
  exact congrArg (fun χ : MState qs => (replay (R.window i).readout).eval
    ((R.window i).post.toX.eval ((MLowGateX.unitary LowGate.id).eval χ))) ee

theorem window_eq (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length)
    (cut : AtErase R S qs b i) :
    (lowWindow R i).pulseX.eval (incoming R b i) = (R.window i).pulseX.eval (incoming R b i) :=
  window_eq_on h.pulseLink hi cut

/-- Lift on *reachable* prefixes. Equal raw states include the readout log,
so every later feedback selector sees the same history in both executions. -/
theorem padded_eq (h : R.Linked S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i) :
    (padded R).eval (MState.init (qs.ket (flipB (qs := qs) (qAt R.data 0) b))) =
      R.nativePulses.eval (MState.init (qs.ket b)) := by
  have loop (n : ℕ) (hn : n ≤ R.sched.length) :
      ((List.range n).map (lowWindow R)).foldl (fun ψ w => w.pulseX.eval ψ) (entry R b) = incoming R b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih (Nat.le_of_succ_le hn)]
      have hi : n < R.sched.length := hn
      refine (window_eq h hi (cuts n hi)).trans ?_
      unfold incoming
      rw [List.range_succ, List.map_append, List.foldl_append]
      rfl
  have body : (lowRun R).pulseBody.eval (entry R b) = R.run.pulseBody.eval (entry R b) := by
    rw [fold_body, fold_body]
    exact loop R.sched.length le_rfl
  refine Eq.trans ?_ (RunLayout.source_prepared h.shape b)
  exact congrArg (MLowGateX.unitary (LowGate.adj (substitutePrep R.run.prep))).eval body

end Shor.VE2.Native.M1
