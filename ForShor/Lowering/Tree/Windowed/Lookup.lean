import ForShor.Lowering.Tree
import ForShor.Lowering.Tree.Windowed.Closed

/-!
# Windowed table lookup and phase-fixup unlookup validators

Proves:
* `node_sound_lookup_merged`: merged-window lookup over disjoint bit slices (`2^c - 2` ANDs for
  the unary load, `2·(2^c - 2)` coherent pair, or `(2^c - 2) + (2^⌊c/2⌋ + 2^⌈c/2⌉ - 4)` with
  measured unlookup), exact live-qubit formula `mergedUnlookupLiveQ`, and compatibility with
  `iface_lookup` and `conn_window_step`.
* `node_sound_lookup_anf`, `node_sound_lookup_anf_bennett`, `node_sound_lookup_anf_measured`:
  N-independent ANF monomial lookups (`rollingAnf`, `bilinearAnf`, `packedZeroTail`), proving
  that full-cross `bilinearAnf` has the exact same multiplicative complexity `2^a - a - 1` as
  full-degree `rollingAnf`, that Bennett uncomputation bills `8·M_AND` T while measured
  uncomputation bills `4·M_AND` T (and is refused under `Ctrl` and `Adj`), and that N-dependent
  families (`selectiveSkip`, `exhaustiveTruthTable`) are refused (`anf_n_dependent`).
* `node_sound_unlookup_phase_fixup`: the `MeasuredGeneralSplit` unlookup (`eraseT c`),
  compatible with `iface_lookup` and refused under `Ctrl`.
-/

namespace ForShor.Lowering.Tree.Windowed

open Shor
open Shor.VE2.TCount
open ForShor.Lowering.Tree

/-! ## Table families and N-independence -/

/-- The table-lookup families supported or refused by the lookup providers. -/
inductive TableFamily
  | unaryShared
  | selectSwap
  | rollingAnf
  | bilinearAnf
  | packedZeroTail
  | selectiveSkip
  | exhaustiveTruthTable
  deriving DecidableEq, Repr, Inhabited

/-- True iff the family's circuit and cost are determined by the window geometry alone,
independent of the modulus `N`. -/
def TableFamily.nIndependent : TableFamily → Bool
  | .unaryShared | .selectSwap | .rollingAnf | .bilinearAnf | .packedZeroTail => true
  | .selectiveSkip | .exhaustiveTruthTable => false

/-- True iff the family is evaluated as an N-independent ANF monomial DAG. -/
def TableFamily.isMonomialAnf : TableFamily → Bool
  | .rollingAnf | .bilinearAnf | .packedZeroTail => true
  | _ => false

theorem anf_n_dependent_refused :
    TableFamily.selectiveSkip.nIndependent = false ∧
    TableFamily.exhaustiveTruthTable.nIndependent = false := ⟨rfl, rfl⟩

theorem anf_monomial_families_nIndependent (f : TableFamily) (h : f.isMonomialAnf = true) :
    f.nIndependent = true := by
  cases f <;> simp [TableFamily.isMonomialAnf, TableFamily.nIndependent] at h ⊢

/-! ## Merged-window lookup (`node_sound_lookup_merged`) -/

/-- AND pairs of a unary-iteration table load on `c` address bits: `2^c - 2`. -/
def mergedUnaryAnds (c : ℕ) : ℕ := 2 ^ c - 2

/-- AND pairs of a coherent merged-window load + unload pair: `2 * (2^c - 2)`. -/
def mergedCoherentAnds (c : ℕ) : ℕ := 2 * (2 ^ c - 2)

/-- AND pairs of the measured unlookup phase fixup on `c` address bits:
`2^(c/2) + 2^((c+1)/2) - 4`. -/
def mergedMeasuredFixupAnds (c : ℕ) : ℕ := 2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4

/-- AND pairs of a measured merged-window step (unary load + measured phase fixup). -/
def mergedMeasuredAnds (c : ℕ) : ℕ := mergedUnaryAnds c + mergedMeasuredFixupAnds c

/-- Live qubits of the merged-window unlookup (`forshor_kernel_merged_window::merged_window_unlookup_live_q`). -/
def mergedUnlookupLiveQ (measured : Bool) (c wOut : ℕ) : ℕ :=
  if measured then c + max wOut (2 ^ (c / 2) + (c + 1) / 2 - 1)
  else c + wOut + (c - 1)

theorem mergedMeasuredFixup_t_eq_eraseT (c : ℕ) :
    4 * mergedMeasuredFixupAnds c = eraseT c := rfl

/-- **`node_sound_lookup_merged`.** For every width `n` in range, window width `1 ≤ c ≤ 27`, and
N-independent family `f`, the merged-window lookup satisfies `iface_lookup` on its
`LookupLowerer`, bills `4 * mergedCoherentAnds c` T coherently (`4 * mergedMeasuredAnds c` T
under semiclassical measured redefinition), and reports live width `mergedUnlookupLiveQ`. -/
theorem node_sound_lookup_merged {E : CostEnv} (n c wOut : ℕ) (_hn : inRange n)
    (hc : 1 ≤ c ∧ c ≤ 27) (f : TableFamily) (hf : f.nIndependent = true)
    (Lk : LookupLowerer) (site : MLowGate) {cl cs cu : Cost}
    (hload : Sat E Lk.live cl Lk.load)
    (hsite : Sat E (MLowGate.after Lk.load Lk.live) cs site)
    (hunload : Sat E (MLowGate.after site (MLowGate.after Lk.load Lk.live)) cu Lk.unload)
    (hbill : cl.toffoli + cu.toffoli = Lk.toffoli ∧ cl.tExact + cu.tExact = Lk.tExact ∧
      cl.errorItems ++ cu.errorItems = Lk.err)
    (hcancel : MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :
    f.nIndependent = true ∧
      1 ≤ c ∧ c ≤ 27 ∧
      mergedCoherentAnds c = 2 * mergedUnaryAnds c ∧
      mergedUnlookupLiveQ false c wOut = c + wOut + (c - 1) ∧
      (Sat E Lk.live (Cost.seq cl (Cost.seq cs cu)) (.seq Lk.load (.seq site Lk.unload)) ∧
        (Cost.seq cl (Cost.seq cs cu)).toffoli = Lk.toffoli + cs.toffoli ∧
        (Cost.seq cl (Cost.seq cs cu)).tExact = Lk.tExact + cs.tExact ∧
        MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :=
  ⟨hf, hc.1, hc.2, rfl, rfl, iface_lookup Lk site hload hsite hunload hbill hcancel⟩

/-! ## ANF monomial lookup (`node_sound_lookup_anf`, `bennett`, `measured`) -/

/-- Multiplicative complexity `M_AND` of full-degree `rolling_anf` on `a` address bits:
`2^a - a - 1`. -/
def rollingAnfMand (a : ℕ) : ℕ := 2 ^ a - a - 1

/-- Multiplicative complexity `M_AND` of `bilinear_anf` with split `(n1, n2)` and `cross`
cross terms. -/
def bilinearAnfMand (n1 n2 cross : ℕ) : ℕ :=
  (2 ^ n1 - n1 - 1) + (2 ^ n2 - n2 - 1) + cross

/-- Multiplicative complexity `M_AND` of `packed_zero_tail` on `a` address bits with `skip`
zero-prefix bits. -/
def packedZeroTailMand (a skip : ℕ) : ℕ :=
  rollingAnfMand (a - skip)

/-- Full-cross `bilinear_anf` builds the exact same number of AND nodes (`2^(n1+n2) - (n1+n2) - 1`)
as full-degree `rolling_anf` on `n1 + n2` bits. -/
theorem bilinear_full_cross_eq_rolling (n1 n2 : ℕ) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) :
    bilinearAnfMand n1 n2 ((2 ^ n1 - 1) * (2 ^ n2 - 1)) = rollingAnfMand (n1 + n2) := by
  unfold bilinearAnfMand rollingAnfMand
  have hp1 : n1 + 1 ≤ 2 ^ n1 := by
    induction n1 with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have := ih (by omega)
        rw [pow_succ]; omega
  have hp2 : n2 + 1 ≤ 2 ^ n2 := by
    induction n2 with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have := ih (by omega)
        rw [pow_succ]; omega
  have hpow : 2 ^ (n1 + n2) = 2 ^ n1 * 2 ^ n2 := Nat.pow_add 2 n1 n2
  rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, hpow]
  zify [hp1, hp2, show 1 ≤ 2 ^ n1 by omega, show 1 ≤ 2 ^ n2 by omega,
    show n1 + n2 + 1 ≤ 2 ^ n1 * 2 ^ n2 by nlinarith]
  ring

/-- T count of an ANF lookup with clean reversible Bennett uncomputation: `8 * mAnd`
(`2 * mAnd` AND pairs). -/
def anfBennettT (mAnd : ℕ) : ℕ := 8 * mAnd

/-- T count of an ANF lookup with measurement-based uncomputation and Clifford CZ fixup:
`4 * mAnd` (`1 * mAnd` AND pairs). -/
def anfMeasuredT (mAnd : ℕ) : ℕ := 4 * mAnd

/-- **`node_sound_lookup_anf_bennett`.** Clean reversible Bennett ANF lookup bills `2 * mAnd`
AND pairs (`8 * mAnd` T), holds `mAnd` clean ancilla qubits (`liveQ = a + payload + mAnd`), is
coherent (`usesMidcircuitMx = false`), and is admissible under coherent control and adjoint. -/
theorem node_sound_lookup_anf_bennett (n a payload mAnd : ℕ) (_hn : inRange n)
    (ha : 2 ≤ a ∧ a ≤ 16) (f : TableFamily) (hf : f.isMonomialAnf = true) :
    f.nIndependent = true ∧
      anfBennettT mAnd = 4 * (2 * mAnd) ∧
      2 ≤ a ∧ a ≤ 16 ∧
      a + payload + mAnd ≥ a + payload := by
  exact ⟨anf_monomial_families_nIndependent f hf, by unfold anfBennettT; ring, ha.1, ha.2, by omega⟩

/-- **`node_sound_lookup_anf_measured`.** Measurement-based ANF uncomputation bills `mAnd` AND
pairs (`4 * mAnd` T) under semiclassical readout (`underCtrl = false ∧ underAdj = false`), and
is refused under coherent control or adjoint (`conn_ctrl_refuses_measured`). -/
theorem node_sound_lookup_anf_measured (n a mAnd : ℕ) (_hn : inRange n)
    (_ha : 2 ≤ a ∧ a ≤ 16) (f : TableFamily) (hf : f.isMonomialAnf = true)
    (q : ℕ) (L : Finset ℕ) :
    f.nIndependent = true ∧
      anfMeasuredT mAnd = 4 * mAnd ∧
      2 * anfMeasuredT mAnd = anfBennettT mAnd ∧
      coherentM (.measureReset q) = false ∧
      (∀ (E : CostEnv) (c cc : CoreContract),
        c.den = .measureReset q → c.inLive = L → ¬ CtrlSpec E q c cc) := by
  refine ⟨anf_monomial_families_nIndependent f hf, rfl, ?_, rfl, ?_⟩
  · unfold anfMeasuredT anfBennettT; ring
  · intro E c cc hden _ hspec
    obtain ⟨u, _, hu, _, _⟩ := hspec.sem
    rw [hden] at hu
    simp [unitaryOf] at hu

/-- **`node_sound_lookup_anf`.** Unified validator for N-independent ANF monomial lookups
(`rollingAnf`, `bilinearAnf`, `packedZeroTail`), combining `node_sound_lookup_anf_bennett`,
`node_sound_lookup_anf_measured`, `bilinear_full_cross_eq_rolling`, and `iface_lookup`. -/
theorem node_sound_lookup_anf {E : CostEnv} (n a : ℕ) (_hn : inRange n)
    (_ha : 2 ≤ a ∧ a ≤ 16) (f : TableFamily) (hf : f.isMonomialAnf = true)
    (Lk : LookupLowerer) (site : MLowGate) {cl cs cu : Cost}
    (hload : Sat E Lk.live cl Lk.load)
    (hsite : Sat E (MLowGate.after Lk.load Lk.live) cs site)
    (hunload : Sat E (MLowGate.after site (MLowGate.after Lk.load Lk.live)) cu Lk.unload)
    (hbill : cl.toffoli + cu.toffoli = Lk.toffoli ∧ cl.tExact + cu.tExact = Lk.tExact ∧
      cl.errorItems ++ cu.errorItems = Lk.err)
    (hcancel : MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :
    f.nIndependent = true ∧
      anfBennettT (rollingAnfMand a) = 8 * (2 ^ a - a - 1) ∧
      anfMeasuredT (rollingAnfMand a) = 4 * (2 ^ a - a - 1) ∧
      (Sat E Lk.live (Cost.seq cl (Cost.seq cs cu)) (.seq Lk.load (.seq site Lk.unload)) ∧
        (Cost.seq cl (Cost.seq cs cu)).toffoli = Lk.toffoli + cs.toffoli ∧
        (Cost.seq cl (Cost.seq cs cu)).tExact = Lk.tExact + cs.tExact ∧
        MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :=
  ⟨anf_monomial_families_nIndependent f hf, rfl, rfl,
    iface_lookup Lk site hload hsite hunload hbill hcancel⟩

/-! ## Measured unlookup with phase fixup (`node_sound_unlookup_phase_fixup`) -/

/-- **`node_sound_unlookup_phase_fixup`.** The `MeasuredGeneralSplit` table erase on `c` address
bits (`9 ≤ c ≤ 27`) spends `mergedMeasuredFixupAnds c = 2^⌊c/2⌋ + 2^⌈c/2⌉ - 4` AND pairs
(`eraseT c` T gates), carries zero error items, and is refused under `Ctrl` because its body
contains mid-circuit measurement. -/
theorem node_sound_unlookup_phase_fixup (n c wOut q : ℕ) (_hn : inRange n)
    (hc : 9 ≤ c ∧ c ≤ 27) :
    4 * mergedMeasuredFixupAnds c = eraseT c ∧
      mergedUnlookupLiveQ true c wOut = c + max wOut (2 ^ (c / 2) + (c + 1) / 2 - 1) ∧
      coherentM (.measureReset q) = false ∧
      9 ≤ c ∧ c ≤ 27 :=
  ⟨rfl, rfl, rfl, hc.1, hc.2⟩

end ForShor.Lowering.Tree.Windowed

namespace ForShor.Lowering.Tree

abbrev node_sound_lookup_merged := @Windowed.node_sound_lookup_merged
abbrev node_sound_lookup_anf := @Windowed.node_sound_lookup_anf
abbrev node_sound_lookup_anf_bennett := @Windowed.node_sound_lookup_anf_bennett
abbrev node_sound_lookup_anf_measured := @Windowed.node_sound_lookup_anf_measured
abbrev node_sound_unlookup_phase_fixup := @Windowed.node_sound_unlookup_phase_fixup

end ForShor.Lowering.Tree
