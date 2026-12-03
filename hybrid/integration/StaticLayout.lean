import Premises2048
import ScratchFreeConfig

/-!
# Static layout: allocated qubits, reserves included

The board's `qubits_layout` is the static allocation of ForShor's reference layout
(`policy_shor_price.py` `layout_qubits`: `xW + yW + workW + scratchW + Σ reserves + 1`, the `1` being
the flag). ForShor's Lean has no named total; its layout (`Reference.allocateReferenceLayout`) places
every register, active bits then reserve, contiguously from qubit `0` up to the flag, so the
counterpart is `referenceFlag + 1`. Here:

* `allocation regs singles`: the qubits a layout allocates (every owned qubit, active and reserve, of
  the listed registers, and the listed single qubits); the static total is its `card`.
* `referenceAllocation L inst m` (coherent readout: the whole exponent register with its reserve) and
  `referenceMeasuredAllocation` (measured readout: the exponent register replaced by the single
  recycled control, qubit `0` = `x.active[0]`). `card_referenceAllocation`: the card is
  `referenceFlag + 1 = xW + Rx + yW + Ry + workW + Rwork + scratchW + Rscratch + 1`, the Python
  formula's shape.
* The scratch-free layout family `sfX | sfData | sfWork | flag` (no scratch register at all),
  with reserve sizes `SFReserves` and the hybrid's `ScratchFreeConfig` on it (`sfConfig`), for
  every modulus, multiplier, level and control in the exponent region.
* `exists_pools_fit_iff`: pools with `Pools ∧ SitesFit L` exist iff
  `poolNeed L (coreWidths N ℓ) + (1, 1) ≤ (Rdata, Rwork)` (the `+1`s are the carry bit and the
  Step-4 helper, `data.reserve[0]` / `work.reserve[0]`; `poolNeed` already holds the sign bit).
  `leafCapacity_iff`: `LeafCapacity ↔ 3 ≤ Rdata ∧ 2 ≤ Rwork`. `premises_iff`: all of them iff
  `Rdata ≥ max 3 (nx + 1)`, `Rwork ≥ max 2 (nz + 1)`. `approx_premises_iff`: the same with the
  approximate core's retained terms added to the width list.
* `minReserves`, `hybridStaticTotal`: the least reserves and the least static total;
  `static_minimal`: at the least reserves every premise holds and the total is
  `hybridStaticTotal`; every layout of the family on which the premises hold allocates at least that.
* The exponent register's reserve on the coherent readout is ForShor's QFT requirement
  (`xReserve_iff`: `L.QFTReserveOK (sfX xw R) ↔ qres_P(xw) ≤ Rx`); on the measured readout
  the exponent region is the single control with no reserve.
-/

namespace Hybrid

open Shor ArithmeticAQFT HybridLayout

namespace StaticLayout

/-! ## Static allocation -/

/-- The qubits a layout allocates: every owned qubit (active and reserve) of the listed registers,
and the listed single qubits. -/
def allocation (regs : List ExtReg) (singles : List ℕ) : Finset ℕ :=
  (regs.flatMap ExtReg.ownedQubits ++ singles).toFinset

theorem mem_allocation {regs : List ExtReg} {singles : List ℕ} {q : ℕ} :
    q ∈ allocation regs singles ↔ (∃ r ∈ regs, q ∈ r.ownedQubits) ∨ q ∈ singles := by
  simp [allocation]

theorem card_eq_of_mem_iff {S : Finset ℕ} {M : ℕ} (h : ∀ q, q ∈ S ↔ q < M) : S.card = M := by
  have e : S = Finset.range M := by
    ext q
    simp [h]
  rw [e, Finset.card_range]

theorem mem_interval_iff {lo n q : ℕ} : q ∈ (Reg.interval lo n).qubits ↔ lo ≤ q ∧ q < lo + n := by
  constructor
  · exact Reference.mem_interval_bounds
  · rintro ⟨h1, h2⟩
    change q ∈ (List.range n).map (fun i => lo + i)
    exact List.mem_map.mpr ⟨q - lo, List.mem_range.mpr (by omega), by omega⟩

theorem mem_block_iff {lo n r q : ℕ} :
    q ∈ (block lo n r).ownedQubits ↔ lo ≤ q ∧ q < lo + n + r := by
  simp only [block, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append, mem_interval_iff]
  omega

theorem mem_x_iff {N : ℕ} {R : ReserveSizes} {q : ℕ} :
    q ∈ (x N R).ownedQubits ↔ q < xWidth N + R.x := by
  simp only [x, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append, mem_interval_iff]
  omega

@[simp] theorem block_width (lo n r : ℕ) : (block lo n r).width = n := by
  simp [block, ExtReg.width]

@[simp] theorem block_capacity (lo n r : ℕ) : (block lo n r).capacity = r := by
  simp [block, ExtReg.capacity]

theorem regSize_block_active (lo n r : ℕ) : regSize (block lo n r).active = n :=
  block_width lo n r

/-! ## ForShor's reference layout -/

/-- The static allocation of the reference family (`HybridLayout`) at reserves `R`. -/
def familyAllocation (N ℓ : ℕ) (R : ReserveSizes) : Finset ℕ :=
  allocation [x N R, data N R, work N ℓ R, scratch N ℓ R] [flag N ℓ R]

theorem flag_succ_eq (N ℓ : ℕ) (R : ReserveSizes) :
    flag N ℓ R + 1 = xWidth N + R.x + dataWidth N + R.data + workWidth N ℓ + R.work +
      scratchWidth N ℓ + R.scratch + 1 := by
  unfold flag scratchStart workStart dataStart
  omega

theorem mem_familyAllocation {N ℓ : ℕ} {R : ReserveSizes} {q : ℕ} :
    q ∈ familyAllocation N ℓ R ↔ q < flag N ℓ R + 1 := by
  simp only [familyAllocation, mem_allocation, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, mem_x_iff, data, work, scratch, mem_block_iff]
  unfold flag scratchStart workStart dataStart
  omega

/-- **The family's static total**: everything from qubit `0` to the flag. -/
theorem card_familyAllocation (N ℓ : ℕ) (R : ReserveSizes) :
    (familyAllocation N ℓ R).card = flag N ℓ R + 1 :=
  card_eq_of_mem_iff fun _ => mem_familyAllocation

/-- **ForShor's static allocation** of the reference layout `allocateReferenceLayout L inst m`
(the coherent readout): the exponent, data, work and scratch registers with their reserves, and
the flag. -/
def referenceAllocation (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Finset ℕ :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  allocation [Lay.x, Lay.data, Lay.work, Lay.scratch] [Lay.flag]

theorem referenceAllocation_eq (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : referenceAllocation L inst m = familyAllocation inst.N m (referenceReserves L inst m) :=
  rfl

/-- **ForShor's static total** (the board's `qubits_layout` shape): `referenceFlag + 1`, i.e. the
four active widths, the four reserve sizes, and the flag. -/
theorem card_referenceAllocation (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) :
    (referenceAllocation L inst m).card = PhaseProductLowerer.Reference.referenceFlag L inst m + 1 ∧
      (referenceAllocation L inst m).card =
        Reference.referenceXWidth inst + PhaseProductLowerer.Reference.referenceXReserveSize L inst m +
          Reference.referenceDataWidth inst + PhaseProductLowerer.Reference.referenceDataReserveSize L inst m +
          Reference.referenceWorkWidth inst m + PhaseProductLowerer.Reference.referenceWorkReserveSize L inst m +
          Reference.referenceScratchWidth inst m + PhaseProductLowerer.Reference.referenceScratchReserveSize L inst m + 1 := by
  rw [referenceAllocation_eq, card_familyAllocation]
  exact ⟨rfl, flag_succ_eq _ _ _⟩

/-- The measured readout's allocation on the reference family: the single recycled control
(qubit `0`), data, work, scratch (with reserves) and the flag. -/
def familyMeasuredAllocation (N ℓ : ℕ) (R : ReserveSizes) : Finset ℕ :=
  allocation [data N R, work N ℓ R, scratch N ℓ R] [0, flag N ℓ R]

/-- The recycled control `x.active[0]` is qubit `0`. -/
theorem firstControl_eq_zero {N : ℕ} (R : ReserveSizes) (hN : 1 < N) : firstControl N R hN = 0 := by
  simp [firstControl, x, Reg.get, Reg.interval, ExtReg.withReserve]

theorem one_le_xWidth {N : ℕ} (hN : 1 < N) : 1 ≤ xWidth N := by
  have := x_active_pos (N := N) ⟨0, 0, 0, 0⟩ hN
  simp [x, regSize, Reg.width, Reg.interval] at this
  omega

theorem card_insert_Ico {a b : ℕ} (ha : 0 < a) :
    (insert 0 (Finset.Ico a b)).card = 1 + (b - a) := by
  rw [Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
  omega

/-- **The measured readout's static total on the reference family**: one control plus everything
from the data register to the flag. -/
theorem card_familyMeasuredAllocation {N : ℕ} (hN : 1 < N) (ℓ : ℕ) (R : ReserveSizes) :
    (familyMeasuredAllocation N ℓ R).card =
      1 + (dataWidth N + R.data + workWidth N ℓ + R.work + scratchWidth N ℓ + R.scratch + 1) := by
  have hx := one_le_xWidth hN
  have e : familyMeasuredAllocation N ℓ R =
      insert 0 (Finset.Ico (dataStart N R) (flag N ℓ R + 1)) := by
    ext q
    simp only [familyMeasuredAllocation, mem_allocation, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, data, work, scratch, mem_block_iff,
      Finset.mem_insert, Finset.mem_Ico]
    unfold flag scratchStart workStart dataStart
    omega
  rw [e, card_insert_Ico (by unfold dataStart; omega)]
  unfold flag scratchStart workStart
  omega

/-- The registers the hybrid core runs on when placed on the reference family (the scratch
register is allocated but unused, `hybridCoreWith_excludes_scratch`): coherent readout. -/
def familyCoreAllocation (N ℓ : ℕ) (R : ReserveSizes) : Finset ℕ :=
  allocation [x N R, data N R, work N ℓ R] [flag N ℓ R]

/-- The same under the measured readout (the recycled control, qubit `0`, for the exponent
register). -/
def familyCoreMeasuredAllocation (N ℓ : ℕ) (R : ReserveSizes) : Finset ℕ :=
  allocation [data N R, work N ℓ R] [0, flag N ℓ R]

theorem card_familyCoreAllocation (N ℓ : ℕ) (R : ReserveSizes) :
    (familyCoreAllocation N ℓ R).card =
      xWidth N + R.x + dataWidth N + R.data + workWidth N ℓ + R.work + 1 := by
  have e : familyCoreAllocation N ℓ R = insert (flag N ℓ R) (Finset.range (scratchStart N ℓ R)) := by
    ext q
    simp only [familyCoreAllocation, mem_allocation, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, mem_x_iff, data, work, mem_block_iff, Finset.mem_insert,
      Finset.mem_range]
    unfold flag scratchStart workStart dataStart
    omega
  rw [e, Finset.card_insert_of_notMem (by simp; unfold flag; omega), Finset.card_range]
  unfold scratchStart workStart dataStart
  omega

theorem card_familyCoreMeasuredAllocation {N : ℕ} (hN : 1 < N) (ℓ : ℕ) (R : ReserveSizes) :
    (familyCoreMeasuredAllocation N ℓ R).card =
      1 + (dataWidth N + R.data + workWidth N ℓ + R.work + 1) := by
  have hx := one_le_xWidth hN
  have e : familyCoreMeasuredAllocation N ℓ R =
      insert 0 (insert (flag N ℓ R) (Finset.Ico (dataStart N R) (scratchStart N ℓ R))) := by
    ext q
    simp only [familyCoreMeasuredAllocation, mem_allocation, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, data, work, mem_block_iff, Finset.mem_insert,
      Finset.mem_Ico]
    unfold flag scratchStart workStart dataStart
    omega
  have h0 : 0 ∉ insert (flag N ℓ R) (Finset.Ico (dataStart N R) (scratchStart N ℓ R)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico, not_or]
    unfold flag scratchStart workStart dataStart
    omega
  have hf : flag N ℓ R ∉ Finset.Ico (dataStart N R) (scratchStart N ℓ R) := by
    simp only [Finset.mem_Ico, not_and, not_lt]
    unfold flag
    omega
  rw [e, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hf, Nat.card_Ico]
  unfold scratchStart workStart dataStart
  omega

/-- ForShor's reference layout under the measured readout. -/
def referenceMeasuredAllocation (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : Finset ℕ :=
  familyMeasuredAllocation inst.N m (referenceReserves L inst m)

/-! ## The scratch-free layout family -/

/-- Reserve sizes of the scratch-free family: exponent region, data, work. -/
structure SFReserves where
  x : ℕ
  data : ℕ
  work : ℕ

section Family
variable (N ℓ xw : ℕ) (R : SFReserves)

/-- The exponent region at qubit `0`: `xw` active qubits and `R.x` reserve (the coherent readout's
exponent register, or the measured readout's single control with `xw = 1`, `R.x = 0`). -/
def sfX : ExtReg := block 0 xw R.x
def sfDataStart : ℕ := xw + R.x
def sfData : ExtReg := block (sfDataStart xw R) (dataWidth N) R.data
def sfWorkStart : ℕ := sfDataStart xw R + dataWidth N + R.data
def sfWork : ExtReg := block (sfWorkStart N xw R) (workWidth N ℓ) R.work
/-- The flag sits directly above the work reserve: there is no scratch register. -/
def sfFlag : ℕ := sfWorkStart N xw R + workWidth N ℓ + R.work

/-- **The scratch-free static allocation.** -/
def sfAllocation : Finset ℕ := allocation [sfX xw R, sfData N xw R, sfWork N ℓ xw R] [sfFlag N ℓ xw R]

theorem mem_sfAllocation {q : ℕ} : q ∈ sfAllocation N ℓ xw R ↔ q < sfFlag N ℓ xw R + 1 := by
  simp only [sfAllocation, mem_allocation, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, sfX, sfData, sfWork, mem_block_iff]
  unfold sfFlag sfWorkStart sfDataStart
  omega

/-- **The scratch-free static total**: `xw + Rx + d + Rdata + w + Rwork + 1`. -/
theorem card_sfAllocation :
    (sfAllocation N ℓ xw R).card =
      xw + R.x + dataWidth N + R.data + workWidth N ℓ + R.work + 1 := by
  rw [card_eq_of_mem_iff fun _ => mem_sfAllocation N ℓ xw R]
  unfold sfFlag sfWorkStart sfDataStart
  omega

end Family

section FamilyFacts
variable {N ℓ xw : ℕ} {R : SFReserves}

private theorem ownedDisjoint_of_sep {a b : ExtReg} (k : ℕ) (ha : ∀ q ∈ a.ownedQubits, q < k)
    (hb : ∀ q ∈ b.ownedQubits, k ≤ q) : ExtReg.OwnedDisjoint a b := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q h₁ h₂
  have := ha q h₁
  have := hb q h₂
  omega

theorem sfData_work_disjoint : ExtReg.OwnedDisjoint (sfData N xw R) (sfWork N ℓ xw R) :=
  ownedDisjoint_of_sep (sfWorkStart N xw R)
    (fun _ h => by have := mem_block_iff.mp h; unfold sfWorkStart; omega)
    (fun _ h => (mem_block_iff.mp h).1)

theorem sfFlag_not_data : sfFlag N ℓ xw R ∉ (sfData N xw R).ownedQubits := fun h => by
  have := mem_block_iff.mp h
  unfold sfFlag sfWorkStart at *
  omega

theorem sfFlag_not_work : sfFlag N ℓ xw R ∉ (sfWork N ℓ xw R).ownedQubits := fun h => by
  have := mem_block_iff.mp h
  unfold sfFlag at *
  omega

theorem sfCtrl_not_data {ctrl : ℕ} (h : ctrl < xw + R.x) : ctrl ∉ (sfData N xw R).ownedQubits :=
  fun hm => by
    have := mem_block_iff.mp hm
    unfold sfDataStart at this
    omega

theorem sfCtrl_not_work {ctrl : ℕ} (h : ctrl < xw + R.x) : ctrl ∉ (sfWork N ℓ xw R).ownedQubits :=
  fun hm => by
    have := mem_block_iff.mp hm
    unfold sfWorkStart sfDataStart at this
    omega

theorem sfCtrl_ne_flag {ctrl : ℕ} (h : ctrl < xw + R.x) : ctrl ≠ sfFlag N ℓ xw R := by
  unfold sfFlag sfWorkStart sfDataStart
  omega

theorem sfPrecision :
    Algorithm1Precision (Reference.referencePrecision ℓ) (sfData N xw R).active
      (sfWork N ℓ xw R).active :=
  ⟨Reference.referencePrecision_pos ℓ, Reference.referencePrecision_lt_half ℓ, by
    rw [sfData, sfWork, regSize_block_active, regSize_block_active, workWidth,
      Reference.algorithm1ExtraBits_referencePrecision]⟩

end FamilyFacts

/-- **The hybrid's scratch-free configuration on the scratch-free family**: one controlled
multiplication by `c` (coprime to `N`), controlled by any qubit of the exponent region, at level
`ℓ`, for every modulus `N ≥ 2`. Needs ForShor's `ModMulCircuitWorkspaceOK` (two data reserve
bits, one work reserve bit). -/
def sfConfig (N ℓ xw : ℕ) (R : SFReserves) (hN : 1 < N) (hd : 2 ≤ R.data) (hw : 1 ≤ R.work)
    (c : ℕ) (hc : Nat.Coprime c N) (ctrl : ℕ) (hctrl : ctrl < xw + R.x) :
    ScratchFreeConfig (Reference.referencePrecision ℓ) where
  N := N
  data := sfData N xw R
  work := sfWork N ℓ xw R
  c := c
  flag := sfFlag N ℓ xw R
  ctrl := ctrl
  modulus_gt_one := hN
  data_capacity := by
    rw [ASize, sfData, regSize_block_active]
    exact (lt_two_pow_dataWidth N).le
  precision := sfPrecision
  circuit_workspace := ⟨by simpa [ExtReg.CanGrow, sfData] using hd,
    by simpa [ExtReg.CanGrow, sfWork] using hw, sfData_work_disjoint⟩
  coprime := hc
  layout := ⟨sfData_work_disjoint, sfFlag_not_data, sfFlag_not_work, sfCtrl_not_data hctrl,
    sfCtrl_not_work hctrl, sfCtrl_ne_flag hctrl⟩

/-- The 2-adic valuation of `N` the core splits the work register by. -/
def nVal (N : ℕ) : ℕ := valuationFuel (dataWidth N) N

theorem nVal_lt {N : ℕ} (hN : 1 < N) : nVal N < dataWidth N := by
  obtain ⟨_, _, _, _, h⟩ := valuation_factor (dataWidth N) N (by omega) (lt_two_pow_dataWidth N)
  exact h

theorem nVal_eq_zero_of_odd {N : ℕ} (hN : 1 < N) (hodd : N % 2 = 1) : nVal N = 0 := by
  have h2 := two_le_dataWidth hN
  unfold nVal
  obtain ⟨k, hk⟩ : ∃ k, dataWidth N = k + 1 := ⟨dataWidth N - 1, by omega⟩
  rw [hk]
  simp [valuationFuel, show N ≠ 0 by omega, hodd]

/-- The operand widths of every policy site of the core at modulus `N`, level `ℓ`. -/
def coreWidths (N ℓ : ℕ) : List (ℕ × ℕ) := coreSiteWidths (dataWidth N) (workWidth N ℓ) (nVal N)

/-- The operand widths of the approximate core's retained terms at cutoffs `t1`, `t2`, `t5`. -/
def approxWidths (N ℓ t1 t2 t5 : ℕ) : List (ℕ × ℕ) :=
  approxSiteWidths (dataWidth N) (workWidth N ℓ) t1 t2 t5

/-! ## `poolNeed` over concatenated width lists -/

theorem widthFit_append {L : PhaseProductLowerer} {S T : List (ℕ × ℕ)} {nx nz : ℕ} :
    WidthFit L (S ++ T) nx nz ↔ WidthFit L S nx nz ∧ WidthFit L T nx nz := by
  unfold WidthFit
  rw [List.forall_mem_append]

theorem poolNeedOf_append (res : ℕ → ℕ → ℕ × ℕ) (S T : List (ℕ × ℕ)) :
    poolNeedOf res (S ++ T) =
      (max (poolNeedOf res S).1 (poolNeedOf res T).1, max (poolNeedOf res S).2 (poolNeedOf res T).2) := by
  induction S with
  | nil => simp [poolNeedOf]
  | cons p S ih =>
    rw [List.cons_append, poolNeedOf_cons, poolNeedOf_cons, ih]
    simp only [max_assoc]

theorem poolNeed_append (L : PhaseProductLowerer) (S T : List (ℕ × ℕ)) :
    poolNeed L (S ++ T) =
      (max (poolNeed L S).1 (poolNeed L T).1, max (poolNeed L S).2 (poolNeed L T).2) :=
  poolNeedOf_append _ S T

/-! ## The premises on the scratch-free family, and the least reserves -/

section Premises
variable {N ℓ xw : ℕ} {R : SFReserves} {hN : 1 < N} {hd : 2 ≤ R.data} {hw : 1 ≤ R.work} {c : ℕ}
  {hc : Nat.Coprime c N} {ctrl : ℕ} {hctrl : ctrl < xw + R.x}

private theorem work_two_le (hN : 1 < N) : 2 ≤ workWidth N ℓ := by
  have := two_le_dataWidth hN
  unfold workWidth
  omega

theorem sfConfig_profile : (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).Profile :=
  ⟨by change 2 ≤ (sfData N xw R).width; rw [sfData, block_width]; exact two_le_dataWidth hN,
    by rw [ASize]; change N < 2 ^ regSize (sfData N xw R).active
       rw [sfData, regSize_block_active]; exact lt_two_pow_dataWidth N⟩

/-- **`LeafCapacity` (the empty-band witness's leaf QFTs on work and carry) iff the reserves hold
`(3, 2)`.** -/
theorem leafCapacity_iff :
    (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).LeafCapacity ↔ 3 ≤ R.data ∧ 2 ≤ R.work := by
  have hg : (sfData N xw R).CanGrow 1 := by simpa [ExtReg.CanGrow, sfData] using le_trans (by decide) hd
  have hcw : 2 ≤ ((sfData N xw R).grow 1).width := by
    rw [ExtReg.width_grow _ 1 hg, sfData, block_width]
    have := two_le_dataWidth hN
    omega
  have hcc : ((sfData N xw R).grow 1).capacity = R.data - 1 := by
    rw [ExtReg.capacity_grow _ _ hg, sfData, block_capacity]
  have hww : 2 ≤ (sfWork N ℓ xw R).width := by
    rw [sfWork, block_width]
    exact work_two_le hN
  have hwc : (sfWork N ℓ xw R).capacity = R.work := by rw [sfWork, block_capacity]
  constructor
  · intro h
    have h1 := (qftReserveOK_P₀_iff _).mp h.work hww
    have h2 := (qftReserveOK_P₀_iff _).mp h.dataCarry hcw
    change 2 ≤ (sfWork N ℓ xw R).capacity at h1
    change 2 ≤ ((sfData N xw R).grow 1).capacity at h2
    rw [hwc] at h1
    rw [hcc] at h2
    exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(qftReserveOK_P₀_iff _).mpr fun _ => by
        change 2 ≤ (sfWork N ℓ xw R).capacity
        rw [hwc]; exact h2,
      (qftReserveOK_P₀_iff _).mpr fun _ => by
        change 2 ≤ ((sfData N xw R).grow 1).capacity
        rw [hcc]; omega⟩

private theorem ghost_facts :
    let sf := sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl
    let ctx := sf.ghostCtx (sf.ghostAbove ∅)
    0 < ctx.work.width ∧ valuation ctx ≤ ctx.work.width ∧
      coreSiteWidths ctx.data.width ctx.work.width (valuation ctx) = coreWidths N ℓ ∧
      ctx.data.width = dataWidth N ∧ ctx.work.width = workWidth N ℓ ∧
      ctx.data.capacity = R.data ∧ ctx.work.capacity = R.work := by
  intro sf ctx
  have hdw : ctx.data.width = dataWidth N := by
    change (sfData N xw R).width = _
    rw [sfData, block_width]
  have hww : ctx.work.width = workWidth N ℓ := by
    change (sfWork N ℓ xw R).width = _
    rw [sfWork, block_width]
  have hv : valuation ctx = nVal N := by
    change valuationFuel ctx.data.width N = _
    rw [hdw]
    rfl
  have h2 := work_two_le (ℓ := ℓ) hN
  have hlt := nVal_lt hN
  refine ⟨by omega, ?_, ?_, hdw, hww, ?_, ?_⟩
  · rw [hv, hww]
    unfold workWidth
    omega
  · rw [hdw, hww, hv]
    rfl
  · change (sfData N xw R).capacity = _
    rw [sfData, block_capacity]
  · change (sfWork N ℓ xw R).capacity = _
    rw [sfWork, block_capacity]

/-- **Least reserves for a policy's pools (scratch-free)**: pools with `Pools ∧ SitesFit L` exist
iff the data reserve holds the carry bit plus `poolNeed.1` and the work reserve holds the Step-4
helper plus `poolNeed.2`. -/
theorem exists_pools_fit_iff (L : PhaseProductLowerer) :
    (∃ pl, (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).SitesFit L pl) ↔
      (poolNeed L (coreWidths N ℓ)).1 + 1 ≤ R.data ∧
        (poolNeed L (coreWidths N ℓ)).2 + 1 ≤ R.work := by
  set sf := sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl
  set g := sf.ghostAbove ∅
  obtain ⟨hwp, hv, hS, -, -, hdc, hwc⟩ := ghost_facts (hN := hN) (hd := hd) (hw := hw) (c := c)
    (hc := hc) (hctrl := hctrl)
  constructor
  · rintro ⟨pl, hpl, hfit⟩
    have hpl' : CorePools (sf.ghostCtx g) pl := (sf.pools_iff g).mp hpl
    have h := (coreSitesFit_iff_widthFit hpl' hwp hv).mp ((sf.sitesFit_iff g).mp hfit)
    rw [hS, widthFit_iff_poolNeed] at h
    have hs := CorePools.size_le hpl'
    rw [hdc, hwc] at hs
    omega
  · rintro ⟨hx, hz⟩
    obtain ⟨h1, h2⟩ := canonicalPools_coreSitesFit (sf.ghostCtx g) (sf.ghostAbove_iso ∅) hwp hv
      (L := L) (by rw [hdc]; exact hx) (by rw [hwc]; exact hz)
      (by rw [hS, widthFit_iff_poolNeed]; exact ⟨le_rfl, le_rfl⟩)
    exact ⟨_, (sf.pools_iff g).mpr h1, (sf.sitesFit_iff g).mpr h2⟩

/-- **The same with the approximate core's retained terms** (cutoffs `t1`, `t2`, `t5`): the exact
core's sites still apply, so the need is over both width lists. -/
theorem exists_pools_approxFit_iff (L : PhaseProductLowerer) (t1 t2 t5 : ℕ) :
    (∃ pl, (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).SitesFit L pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).ApproxFit L pl t1 t2 t5) ↔
      (poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).1 + 1 ≤ R.data ∧
        (poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).2 + 1 ≤ R.work := by
  set sf := sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl
  set g := sf.ghostAbove ∅
  obtain ⟨hwp, hv, hS, hdw, hww, hdc, hwc⟩ := ghost_facts (hN := hN) (hd := hd) (hw := hw)
    (c := c) (hc := hc) (hctrl := hctrl)
  have hA : approxSiteWidths (sf.ghostCtx g).data.width (sf.ghostCtx g).work.width t1 t2 t5 =
      approxWidths N ℓ t1 t2 t5 := by
    rw [hdw, hww]
    rfl
  have key : ∀ pl, CorePools (sf.ghostCtx g) pl →
      (sf.SitesFit L pl ∧ sf.ApproxFit L pl t1 t2 t5 ↔
        WidthFit L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5) (regSize pl.X) (regSize pl.Z)) := by
    intro pl hpl
    rw [sf.sitesFit_iff g, sf.approxFit_iff g, coreSitesFit_iff_widthFit hpl hwp hv,
      approxSitesFit_iff_widthFit hpl, hS, hA, widthFit_append]
  constructor
  · rintro ⟨pl, hpl, hfit, hafit⟩
    have hpl' : CorePools (sf.ghostCtx g) pl := (sf.pools_iff g).mp hpl
    have h := (key pl hpl').mp ⟨hfit, hafit⟩
    rw [widthFit_iff_poolNeed] at h
    have hs := CorePools.size_le hpl'
    rw [hdc, hwc] at hs
    omega
  · rintro ⟨hx, hz⟩
    have hpl := canonicalPools_corePools (sf.ghostCtx g) (sf.ghostAbove_iso ∅) hwp
      (poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).1
      (poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).2
    have h := (key _ hpl).mpr (by
      rw [widthFit_iff_poolNeed, regSize_canonicalPools_X _ (by rw [hdc]; exact hx),
        regSize_canonicalPools_Z _ (by rw [hwc]; exact hz)]
      exact ⟨le_rfl, le_rfl⟩)
    exact ⟨_, (sf.pools_iff g).mpr hpl, h.1, h.2⟩

/-- **Every reserve premise of the scratch-free core theorems** (`core_eval`, `core_peak`,
`core_reduced`: `Pools`, `SitesFit`, `LeafCapacity`) holds iff `Rdata ≥ max 3 (nx + 1)` and
`Rwork ≥ max 2 (nz + 1)`, `(nx, nz) = poolNeed L (coreWidths N ℓ)`. -/
theorem premises_iff (L : PhaseProductLowerer) :
    ((∃ pl, (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).SitesFit L pl) ∧
      (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).LeafCapacity) ↔
      max 3 ((poolNeed L (coreWidths N ℓ)).1 + 1) ≤ R.data ∧
        max 2 ((poolNeed L (coreWidths N ℓ)).2 + 1) ≤ R.work := by
  rw [exists_pools_fit_iff, leafCapacity_iff, max_le_iff, max_le_iff]
  tauto

/-- **The approximate core's reserve premises** (`approxCore_error`: `Pools`, `SitesFit`,
`ApproxFit`, `LeafCapacity`). -/
theorem approx_premises_iff (L : PhaseProductLowerer) (t1 t2 t5 : ℕ) :
    ((∃ pl, (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).SitesFit L pl ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).ApproxFit L pl t1 t2 t5) ∧
      (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl).LeafCapacity) ↔
      max 3 ((poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).1 + 1) ≤ R.data ∧
        max 2 ((poolNeed L (coreWidths N ℓ ++ approxWidths N ℓ t1 t2 t5)).2 + 1) ≤ R.work := by
  rw [exists_pools_approxFit_iff, leafCapacity_iff, max_le_iff, max_le_iff]
  tauto

end Premises

/-! ## The exponent register's reserve (coherent readout) -/

/-- On the coherent readout the exponent register carries ForShor's QFT, lowered under `L`:
ForShor's reserve requirement on it is `qres_P(xw)`. -/
theorem xReserve_iff (L : PhaseProductLowerer) (xw : ℕ) (R : SFReserves) :
    L.QFTReserveOK (sfX xw R) ↔
      qftReserveNeedOf (L.qftWorkspaceNeed) xw ≤ R.x := by
  constructor
  · intro h
    have := h.reserve_large_enough
    rw [sfX, block_width, block_capacity] at this
    exact this
  · intro h
    exact ⟨by rw [sfX, block_width, block_capacity]; exact h⟩

/-! ## The least static layout -/

/-- The least reserves: data `max 3 (nx + 1)`, work `max 2 (nz + 1)`, exponent region `rx`. -/
def minReserves (L : PhaseProductLowerer) (N ℓ rx : ℕ) : SFReserves :=
  ⟨rx, max 3 ((poolNeed L (coreWidths N ℓ)).1 + 1), max 2 ((poolNeed L (coreWidths N ℓ)).2 + 1)⟩

/-- **The hybrid's least static total**, as a function of `poolNeed L`. -/
def hybridStaticTotal (L : PhaseProductLowerer) (N ℓ xw rx : ℕ) : ℕ :=
  xw + rx + dataWidth N + max 3 ((poolNeed L (coreWidths N ℓ)).1 + 1) + workWidth N ℓ +
    max 2 ((poolNeed L (coreWidths N ℓ)).2 + 1) + 1

theorem minReserves_data (L : PhaseProductLowerer) (N ℓ rx : ℕ) : 2 ≤ (minReserves L N ℓ rx).data :=
  le_trans (by decide) (le_max_left _ _)

theorem minReserves_work (L : PhaseProductLowerer) (N ℓ rx : ℕ) : 1 ≤ (minReserves L N ℓ rx).work :=
  le_trans (by decide) (le_max_left _ _)

/-- **Minimality of the static layout.** At the least reserves every reserve premise holds and
the scratch-free allocation has `hybridStaticTotal` qubits; on any reserves of the family where the
premises hold, the allocation is at least that. -/
theorem static_minimal (L : PhaseProductLowerer) {N : ℕ} (hN : 1 < N) (ℓ xw rx : ℕ) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ctrl < xw + rx) :
    ((∃ pl, (sfConfig N ℓ xw (minReserves L N ℓ rx) hN (minReserves_data L N ℓ rx)
          (minReserves_work L N ℓ rx) c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw (minReserves L N ℓ rx) hN (minReserves_data L N ℓ rx)
          (minReserves_work L N ℓ rx) c hc ctrl hctrl).SitesFit L pl) ∧
      (sfConfig N ℓ xw (minReserves L N ℓ rx) hN (minReserves_data L N ℓ rx)
        (minReserves_work L N ℓ rx) c hc ctrl hctrl).LeafCapacity) ∧
    (sfAllocation N ℓ xw (minReserves L N ℓ rx)).card = hybridStaticTotal L N ℓ xw rx ∧
    ∀ (R : SFReserves) (hd : 2 ≤ R.data) (hw : 1 ≤ R.work) (hctrl' : ctrl < xw + R.x),
      R.x = rx →
      ((∃ pl, (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl').Pools pl ∧
          (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl').SitesFit L pl) ∧
        (sfConfig N ℓ xw R hN hd hw c hc ctrl hctrl').LeafCapacity) →
      hybridStaticTotal L N ℓ xw rx ≤ (sfAllocation N ℓ xw R).card := by
  refine ⟨(premises_iff L).mpr ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · rw [card_sfAllocation]
    rfl
  · intro R hd hw hctrl' hx h
    have h' := (premises_iff L).mp h
    rw [card_sfAllocation, hybridStaticTotal, hx]
    omega

/-- The measured readout's exponent region: the single recycled control, qubit `0`, no reserve. -/
def measuredReserves (L : PhaseProductLowerer) (N ℓ : ℕ) : SFReserves := minReserves L N ℓ 0

/-- The coherent readout's exponent region: `xWidth N` qubits with ForShor's QFT reserve under `L`. -/
def coherentXReserve (L : PhaseProductLowerer) (N : ℕ) : ℕ :=
  qftReserveNeedOf (L.qftWorkspaceNeed) (xWidth N)

/-- **Measured readout**: the hybrid's least static total is `1 + d + max 3 (nx+1) + w +
max 2 (nz+1) + 1`. -/
theorem measuredTotal_eq (L : PhaseProductLowerer) (N ℓ : ℕ) :
    (sfAllocation N ℓ 1 (measuredReserves L N ℓ)).card = hybridStaticTotal L N ℓ 1 0 := by
  rw [card_sfAllocation]
  rfl

/-- **Coherent readout**: the same with the exponent register and its ForShor QFT reserve. -/
theorem coherentTotal_eq (L : PhaseProductLowerer) (N ℓ : ℕ) :
    (sfAllocation N ℓ (xWidth N) (minReserves L N ℓ (coherentXReserve L N))).card =
      hybridStaticTotal L N ℓ (xWidth N) (coherentXReserve L N) := by
  rw [card_sfAllocation]
  rfl

/-- The coherent exponent register of the least layout meets ForShor's QFT reserve requirement. -/
theorem coherent_xReserveOK (L : PhaseProductLowerer) (N ℓ : ℕ) :
    L.QFTReserveOK (sfX (xWidth N) (minReserves L N ℓ (coherentXReserve L N))) :=
  (xReserve_iff L _ _).mpr le_rfl

/-- Every coherent control `x_i` lies in the exponent region. -/
theorem coherentControl_lt (xw : ℕ) (R : SFReserves) (i : Fin (regSize (sfX xw R).active)) :
    (sfX xw R).active.get i < xw + R.x := by
  have h : (sfX xw R).active.get i ∈ (sfX xw R).ownedQubits :=
    List.mem_append_left _ (List.get_mem _ _)
  have := (mem_block_iff.mp h).2
  omega

end StaticLayout

#print axioms StaticLayout.card_familyAllocation
#print axioms StaticLayout.card_referenceAllocation
#print axioms StaticLayout.card_familyMeasuredAllocation
#print axioms StaticLayout.card_familyCoreAllocation
#print axioms StaticLayout.card_familyCoreMeasuredAllocation
#print axioms StaticLayout.card_sfAllocation
#print axioms StaticLayout.sfConfig
#print axioms StaticLayout.leafCapacity_iff
#print axioms StaticLayout.exists_pools_fit_iff
#print axioms StaticLayout.exists_pools_approxFit_iff
#print axioms StaticLayout.premises_iff
#print axioms StaticLayout.approx_premises_iff
#print axioms StaticLayout.xReserve_iff
#print axioms StaticLayout.static_minimal
#print axioms StaticLayout.measuredTotal_eq
#print axioms StaticLayout.coherentTotal_eq

end Hybrid
