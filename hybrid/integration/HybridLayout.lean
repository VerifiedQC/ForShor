import PolicyPeakCore
import ForShor.ShorVerification.Implementation.Reference.Standard.Proofs.Layout

/-!
# The hybrid core on ForShor's reference register family

ForShor's reference layout (`PhaseProductLowerer.Reference.allocateReferenceLayout L inst m`) places, from qubit `0`,

```
x active | x reserve | data active | data reserve | work active | work reserve
  | scratch active | scratch reserve | flag
```

with active widths `log2 (2N²)`, `log2 (2N)`, `log2 (2N) + algorithm1ExtraBitsNat m` and the
comparator width, and with reserve sizes computed from a layout policy `L`. Here the same family
is built with the four reserve sizes as parameters (`ReserveSizes`), so that a submission
policy's pool need can be met; ForShor's own layout is the member at
`referenceReserves L inst m` (`allocateReferenceLayout_eq`, by `rfl`).

* `HybridLayout.config N ℓ R hN hR c hc ctrl hctrl`: the `ModMulConfig (referencePrecision ℓ)` of
  one controlled multiplication by `c` on this layout, for every modulus `N ≥ 2`, every `c` coprime
  to `N`, every precision level `ℓ`, every control `ctrl` outside the four arithmetic registers and
  the flag (`ControlOutside`; every exponent qubit is one, `controlOutside_of_mem_x`).
* `factoringProfile`: `FactoringProfile` of its context, for every `N ≥ 2`.
* `fullControlIsolated`: `FullControlIsolated` of its context, for every such control: the
  coherent readout's `x_i` and the measured readout's recycled control `x.active[0]`
  (`firstControl`). ForShor's own premises hold on the layout (`shorWorkspaceIsolation`,
  `modExpLayout`), and `fullControlIsolated_of_isolation` derives `FullControlIsolated` from them
  for any configuration.
* `p₀Capacity_iff`: `P₀Capacity` iff the reserves hold `(3, 2, 2)` qubits on data, work, scratch.
* `canonicalPools_fit`: `CorePools` (always) and `CoreSitesFit` for the canonical pools from a
  width-only fit, given one more reserve qubit than each pool; `exists_corePools_fit_iff`: some
  pools with `CorePools ∧ CoreSitesFit` exist iff the canonical ones of the least sizes fit.
* `referenceReserves_ready`: every ForShor reference layout, for every layout policy, instance and
  level, has reserves of at least `(3, 2, 2)`.
-/

namespace Hybrid

open Shor ArithmeticAQFT

/-- The reserve sizes of the four registers of the reference family. -/
structure ReserveSizes where
  x : ℕ
  data : ℕ
  work : ℕ
  scratch : ℕ

/-- ForShor's guaranteed minimum (`referenceDataReserveSize = max 2 _`, `referenceWorkReserveSize
= max 1 _`, `referenceScratchReserveSize = max 1 _`): what one multiplication's workspace
(`ModMulCircuitWorkspaceOK`, `CmpLtNWWorkspace`) needs. -/
structure ReserveSizes.Fits (R : ReserveSizes) : Prop where
  data : 2 ≤ R.data
  work : 1 ≤ R.work
  scratch : 1 ≤ R.scratch

/-- The readiness witness `P₀`'s need (`p₀Capacity_iff`). -/
structure ReserveSizes.Ready (R : ReserveSizes) : Prop where
  data : 3 ≤ R.data
  work : 2 ≤ R.work
  scratch : 2 ≤ R.scratch

theorem ReserveSizes.Ready.fits {R : ReserveSizes} (h : R.Ready) : R.Fits :=
  ⟨by have := h.data; omega, by have := h.work; omega, by have := h.scratch; omega⟩

namespace HybridLayout

/-! ## Widths and placement (ForShor's formulas, over `N` and the level `ℓ`) -/

def xWidth (N : ℕ) : ℕ := Nat.log2 (2 * N ^ 2)
def dataWidth (N : ℕ) : ℕ := Nat.log2 (2 * N)
def workWidth (N ℓ : ℕ) : ℕ := dataWidth N + Reference.algorithm1ExtraBitsNat ℓ
def scratchWidth (N ℓ : ℕ) : ℕ :=
  2 + max ((dataWidth N + 1) + workWidth N ℓ) (Nat.log2 (N + 1) + 1 + workWidth N ℓ)

def dataStart (N : ℕ) (R : ReserveSizes) : ℕ := xWidth N + R.x
def workStart (N : ℕ) (R : ReserveSizes) : ℕ := dataStart N R + dataWidth N + R.data
def scratchStart (N ℓ : ℕ) (R : ReserveSizes) : ℕ := workStart N R + workWidth N ℓ + R.work
def flag (N ℓ : ℕ) (R : ReserveSizes) : ℕ := scratchStart N ℓ R + scratchWidth N ℓ + R.scratch

/-- `n` active qubits at `lo`, followed by `r` reserve qubits. -/
def block (lo n r : ℕ) : ExtReg :=
  ExtReg.withReserve (Reg.interval lo n) (Reg.interval (lo + n) r)
    (Reference.interval_disjoint_of_end_le le_rfl)

def x (N : ℕ) (R : ReserveSizes) : ExtReg :=
  ExtReg.withReserve (Reg.interval 0 (xWidth N)) (Reg.interval (xWidth N) R.x)
    (Reference.interval_disjoint_of_end_le (by simp))

def data (N : ℕ) (R : ReserveSizes) : ExtReg := block (dataStart N R) (dataWidth N) R.data
def work (N ℓ : ℕ) (R : ReserveSizes) : ExtReg := block (workStart N R) (workWidth N ℓ) R.work
def scratch (N ℓ : ℕ) (R : ReserveSizes) : ExtReg :=
  block (scratchStart N ℓ R) (scratchWidth N ℓ) R.scratch

/-! ## ForShor's reference layout is a member of the family -/

/-- The reserve sizes ForShor's layout allocates for the layout policy `L`. -/
def referenceReserves (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ReserveSizes :=
  ⟨PhaseProductLowerer.Reference.referenceXReserveSize L inst m, PhaseProductLowerer.Reference.referenceDataReserveSize L inst m,
    PhaseProductLowerer.Reference.referenceWorkReserveSize L inst m, PhaseProductLowerer.Reference.referenceScratchReserveSize L inst m⟩

/-- **ForShor's reference layout is the family at `referenceReserves`**, register by register. -/
theorem allocateReferenceLayout_eq (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) :
    let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
    let R := referenceReserves L inst m
    Lay.x = x inst.N R ∧ Lay.data = data inst.N R ∧ Lay.work = work inst.N m R ∧
      Lay.scratch = scratch inst.N m R ∧ Lay.flag = flag inst.N m R :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Shape -/

section Shape
variable (N ℓ : ℕ) (R : ReserveSizes)

@[simp] theorem x_width : (x N R).width = xWidth N := by simp [x, ExtReg.width]
@[simp] theorem data_width : (data N R).width = dataWidth N := by
  simp [data, block, ExtReg.width]
@[simp] theorem work_width : (work N ℓ R).width = workWidth N ℓ := by
  simp [work, block, ExtReg.width]
@[simp] theorem scratch_width : (scratch N ℓ R).width = scratchWidth N ℓ := by
  simp [scratch, block, ExtReg.width]
@[simp] theorem x_capacity : (x N R).capacity = R.x := by simp [x, ExtReg.capacity]
@[simp] theorem data_capacity : (data N R).capacity = R.data := by
  simp [data, block, ExtReg.capacity]
@[simp] theorem work_capacity : (work N ℓ R).capacity = R.work := by
  simp [work, block, ExtReg.capacity]
@[simp] theorem scratch_capacity : (scratch N ℓ R).capacity = R.scratch := by
  simp [scratch, block, ExtReg.capacity]

theorem regSize_data_active : regSize (data N R).active = dataWidth N := data_width N R
theorem regSize_work_active : regSize (work N ℓ R).active = workWidth N ℓ := work_width N ℓ R
theorem regSize_scratch_active : regSize (scratch N ℓ R).active = scratchWidth N ℓ :=
  scratch_width N ℓ R

end Shape

/-! ## Where the registers sit -/

theorem mem_block {lo n r q : ℕ} (h : q ∈ (block lo n r).ownedQubits) :
    lo ≤ q ∧ q < lo + n + r := by
  simp only [block, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at h
  rcases h with h | h
  · have := Reference.mem_interval_bounds h
    omega
  · have := Reference.mem_interval_bounds h
    omega

section Bounds
variable {N ℓ : ℕ} {R : ReserveSizes} {q : ℕ}

theorem mem_x (h : q ∈ (x N R).ownedQubits) : q < dataStart N R := by
  simp only [x, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at h
  unfold dataStart
  rcases h with h | h
  · have := Reference.mem_interval_bounds h
    omega
  · have := Reference.mem_interval_bounds h
    omega

theorem mem_data (h : q ∈ (data N R).ownedQubits) : dataStart N R ≤ q ∧ q < workStart N R :=
  mem_block h

theorem mem_work (h : q ∈ (work N ℓ R).ownedQubits) :
    workStart N R ≤ q ∧ q < scratchStart N ℓ R :=
  mem_block h

theorem mem_scratch (h : q ∈ (scratch N ℓ R).ownedQubits) :
    scratchStart N ℓ R ≤ q ∧ q < flag N ℓ R :=
  mem_block h

theorem dataStart_le_workStart : dataStart N R ≤ workStart N R := by
  unfold workStart
  omega

theorem workStart_le_scratchStart : workStart N R ≤ scratchStart N ℓ R := by
  unfold scratchStart
  omega

theorem scratchStart_le_flag : scratchStart N ℓ R ≤ flag N ℓ R := by
  unfold flag
  omega

end Bounds

private theorem ownedDisjoint_of_sep {a b : ExtReg} (k : ℕ) (ha : ∀ q ∈ a.ownedQubits, q < k)
    (hb : ∀ q ∈ b.ownedQubits, k ≤ q) : ExtReg.OwnedDisjoint a b := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q h₁ h₂
  have := ha q h₁
  have := hb q h₂
  omega

section Disjoint
variable (N ℓ : ℕ) (R : ReserveSizes)

theorem x_data_disjoint : ExtReg.OwnedDisjoint (x N R) (data N R) :=
  ownedDisjoint_of_sep (dataStart N R) (fun _ h => mem_x h) (fun _ h => (mem_data h).1)

theorem x_work_disjoint : ExtReg.OwnedDisjoint (x N R) (work N ℓ R) :=
  ownedDisjoint_of_sep (dataStart N R) (fun _ h => mem_x h)
    (fun _ h => dataStart_le_workStart.trans (mem_work h).1)

theorem x_scratch_disjoint : ExtReg.OwnedDisjoint (x N R) (scratch N ℓ R) :=
  ownedDisjoint_of_sep (dataStart N R) (fun _ h => mem_x h)
    (fun _ h => (dataStart_le_workStart.trans workStart_le_scratchStart).trans (mem_scratch h).1)

theorem data_work_disjoint : ExtReg.OwnedDisjoint (data N R) (work N ℓ R) :=
  ownedDisjoint_of_sep (workStart N R) (fun _ h => (mem_data h).2) (fun _ h => (mem_work h).1)

theorem data_scratch_disjoint : ExtReg.OwnedDisjoint (data N R) (scratch N ℓ R) :=
  ownedDisjoint_of_sep (workStart N R) (fun _ h => (mem_data h).2)
    (fun _ h => workStart_le_scratchStart.trans (mem_scratch h).1)

theorem work_scratch_disjoint : ExtReg.OwnedDisjoint (work N ℓ R) (scratch N ℓ R) :=
  ownedDisjoint_of_sep (scratchStart N ℓ R) (fun _ h => (mem_work h).2)
    (fun _ h => (mem_scratch h).1)

theorem flag_not_x : flag N ℓ R ∉ (x N R).ownedQubits := fun h => by
  have := mem_x h
  have := (dataStart_le_workStart (N := N) (R := R)).trans
    ((workStart_le_scratchStart (ℓ := ℓ)).trans scratchStart_le_flag)
  omega

theorem flag_not_data : flag N ℓ R ∉ (data N R).ownedQubits := fun h => by
  have := (mem_data h).2
  have := (workStart_le_scratchStart (N := N) (ℓ := ℓ) (R := R)).trans scratchStart_le_flag
  omega

theorem flag_not_work : flag N ℓ R ∉ (work N ℓ R).ownedQubits := fun h => by
  have := (mem_work h).2
  have := scratchStart_le_flag (N := N) (ℓ := ℓ) (R := R)
  omega

theorem flag_not_scratch : flag N ℓ R ∉ (scratch N ℓ R).ownedQubits := fun h => by
  have := (mem_scratch h).2
  omega

end Disjoint

/-! ## One multiplication's workspace -/

section Workspace
variable (N ℓ : ℕ) (R : ReserveSizes) (hR : R.Fits)
include hR

theorem circuitWorkspace : ModMulCircuitWorkspaceOK (data N R) (work N ℓ R) :=
  ⟨by simpa [ExtReg.CanGrow] using hR.data, by simpa [ExtReg.CanGrow] using hR.work,
    data_work_disjoint N ℓ R⟩

theorem dataCarry_width : ((data N R).grow 1).width = dataWidth N + 1 := by
  rw [ExtReg.width_grow _ 1 (by simpa [ExtReg.CanGrow] using (le_trans (by decide) hR.data)),
    data_width]

/-- The Step-4 comparator's workspace on the layout (as ForShor's `LayoutOK.step4Workspace`). -/
def step4Workspace :
    CmpLtNWWorkspace N ((data N R).grow 1) (work N ℓ R) (scratch N ℓ R) (flag N ℓ R) where
  data_can_grow := ExtReg.canGrow_grow (n := 1) (k := 1) (circuitWorkspace N ℓ R hR).1
  mulWorkspace :=
    Gate.PhaseProdWorkspace.ofExtRegs (work N ℓ R) (scratch N ℓ R)
      (circuitWorkspace N ℓ R hR).2.1 (by simpa [ExtReg.CanGrow] using hR.scratch)
      (work_scratch_disjoint N ℓ R)
  mul_xReserve_eq := rfl
  mul_zReserve_eq := rfl
  data_work_disjoint := (circuitWorkspace N ℓ R hR).2.2.grow_left 1
  data_scratch_disjoint := (data_scratch_disjoint N ℓ R).grow_left 1
  work_scratch_disjoint := work_scratch_disjoint N ℓ R
  flag_not_data := by
    rw [Gate.ExtReg.ownedQubits_grow]
    exact flag_not_data N ℓ R
  flag_not_work := flag_not_work N ℓ R
  flag_not_scratch := flag_not_scratch N ℓ R
  scratch_width := by
    unfold cmpLtNWWidth
    change (scratch N ℓ R).width =
      2 + max (((data N R).grow 1).width + (work N ℓ R).width)
        (Nat.log2 (N + 1) + 1 + (work N ℓ R).width)
    rw [dataCarry_width N R hR, work_width, scratch_width]
    rfl

end Workspace

theorem precision (N ℓ : ℕ) (R : ReserveSizes) :
    Algorithm1Precision (Reference.referencePrecision ℓ) (data N R).active (work N ℓ R).active :=
  ⟨Reference.referencePrecision_pos ℓ, Reference.referencePrecision_lt_half ℓ, by
    rw [regSize_data_active, regSize_work_active, workWidth,
      Reference.algorithm1ExtraBits_referencePrecision]⟩

/-! ## The modulus fits the data register -/

theorem two_le_dataWidth {N : ℕ} (hN : 1 < N) : 2 ≤ dataWidth N := by
  unfold dataWidth
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem lt_two_pow_dataWidth (N : ℕ) : N < 2 ^ dataWidth N := by
  unfold dataWidth
  rw [Nat.log2_eq_log_two]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * N)
  rw [pow_succ] at h
  omega

theorem lt_aSize_data (N : ℕ) (R : ReserveSizes) : N < ASize (data N R).active := by
  rw [ASize, regSize_data_active]
  exact lt_two_pow_dataWidth N

/-! ## The configuration -/

/-- A control outside the four arithmetic registers and the flag: below the data register
(the exponent register's region) or above the flag. -/
def ControlOutside (N ℓ : ℕ) (R : ReserveSizes) (ctrl : ℕ) : Prop :=
  ctrl < dataStart N R ∨ flag N ℓ R < ctrl

theorem controlOutside_of_mem_x {N ℓ : ℕ} {R : ReserveSizes} {q : ℕ}
    (h : q ∈ (x N R).ownedQubits) : ControlOutside N ℓ R q :=
  Or.inl (mem_x h)

section Control
variable {N ℓ : ℕ} {R : ReserveSizes} {ctrl : ℕ} (h : ControlOutside N ℓ R ctrl)
include h

private theorem ctrl_sep {lo hi : ℕ} (hlo : dataStart N R ≤ lo) (hhi : hi ≤ flag N ℓ R)
    {q : ℕ} (hq : lo ≤ q ∧ q < hi) : ctrl ≠ q := by
  rcases h with h | h <;> omega

theorem ControlOutside.not_data : ctrl ∉ (data N R).ownedQubits := fun hm =>
  ctrl_sep h le_rfl
    ((workStart_le_scratchStart (ℓ := ℓ)).trans scratchStart_le_flag) (mem_data hm) rfl

theorem ControlOutside.not_work : ctrl ∉ (work N ℓ R).ownedQubits := fun hm =>
  ctrl_sep h dataStart_le_workStart scratchStart_le_flag (mem_work hm) rfl

theorem ControlOutside.not_scratch : ctrl ∉ (scratch N ℓ R).ownedQubits := fun hm =>
  ctrl_sep h (dataStart_le_workStart.trans workStart_le_scratchStart) le_rfl (mem_scratch hm) rfl

theorem ControlOutside.ne_flag : ctrl ≠ flag N ℓ R := by
  have := (dataStart_le_workStart (N := N) (R := R)).trans
    ((workStart_le_scratchStart (ℓ := ℓ)).trans scratchStart_le_flag)
  rcases h with h | h <;> omega

end Control

theorem coreLayout {N ℓ : ℕ} {R : ReserveSizes} {ctrl : ℕ} (h : ControlOutside N ℓ R ctrl) :
    ModMulCoreLayout (data N R) (work N ℓ R) (flag N ℓ R) ctrl :=
  ⟨data_work_disjoint N ℓ R, flag_not_data N ℓ R, flag_not_work N ℓ R, h.not_data, h.not_work,
    h.ne_flag⟩

/-- Algorithm 1's environment on the layout at level `ℓ` (`η = referencePrecision ℓ`). -/
def env (N ℓ : ℕ) (R : ReserveSizes) (hN : 1 < N) (hR : R.Fits) :
    Algorithm1Env (Reference.referencePrecision ℓ) where
  N := N
  data := data N R
  work := work N ℓ R
  scratch := scratch N ℓ R
  modulus_gt_one := hN
  data_capacity := (lt_aSize_data N R).le
  precision := precision N ℓ R
  circuit_workspace := circuitWorkspace N ℓ R hR

/-- **The hybrid's configuration on the reference family.** One controlled
multiplication by `c` (coprime to `N`) controlled by `ctrl`, on the registers of the reference
layout with reserve sizes `R`, at precision level `ℓ`. -/
def config (N ℓ : ℕ) (R : ReserveSizes) (hN : 1 < N) (hR : R.Fits) (c : ℕ)
    (hc : Nat.Coprime c N) (ctrl : ℕ) (hctrl : ControlOutside N ℓ R ctrl) :
    ModMulConfig (Reference.referencePrecision ℓ) where
  env := env N ℓ R hN hR
  c := c
  flag := flag N ℓ R
  ctrl := ctrl
  coprime := hc
  layout := coreLayout hctrl
  step4_workspace := step4Workspace N ℓ R hR

section Config
variable {N ℓ : ℕ} {R : ReserveSizes} {hN : 1 < N} {hR : R.Fits} {c : ℕ}
  {hc : Nat.Coprime c N} {ctrl : ℕ} {hctrl : ControlOutside N ℓ R ctrl}

/-- The context's registers are the layout's. -/
theorem config_context :
    let ctx := configContext (config N ℓ R hN hR c hc ctrl hctrl)
    ctx.N = N ∧ ctx.c = c ∧ ctx.ctrl = ctrl ∧ ctx.data = data N R ∧ ctx.work = work N ℓ R ∧
      ctx.scratch = scratch N ℓ R ∧ ctx.flag = flag N ℓ R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The premises of the core on the layout -/

/-- **`FactoringProfile`, for every modulus `N ≥ 2`.** -/
theorem factoringProfile :
    FactoringProfile (configContext (config N ℓ R hN hR c hc ctrl hctrl)) :=
  ⟨by
    change 2 ≤ (data N R).width
    rw [data_width]
    exact two_le_dataWidth hN, lt_aSize_data N R⟩

/-- **`FullControlIsolated`, for every control outside the arithmetic registers and the flag.** -/
theorem fullControlIsolated :
    FullControlIsolated (configContext (config N ℓ R hN hR c hc ctrl hctrl)) :=
  ⟨hctrl.not_data, hctrl.not_work, hctrl.not_scratch, hctrl.ne_flag⟩

theorem configContext_data_width :
    (configContext (config N ℓ R hN hR c hc ctrl hctrl)).data.width = dataWidth N :=
  data_width N R

theorem configContext_work_width :
    (configContext (config N ℓ R hN hR c hc ctrl hctrl)).work.width = workWidth N ℓ :=
  work_width N ℓ R

theorem configContext_data_capacity :
    (configContext (config N ℓ R hN hR c hc ctrl hctrl)).data.capacity = R.data :=
  data_capacity N R

theorem configContext_work_capacity :
    (configContext (config N ℓ R hN hR c hc ctrl hctrl)).work.capacity = R.work :=
  work_capacity N ℓ R

/-- **`P₀Capacity` holds iff the reserves hold `(3, 2, 2)`** (data with its carry bit, work,
scratch): the readiness witness's leaf QFTs need two spare qubits on each Fourier register. -/
theorem p₀Capacity_iff :
    P₀Capacity (configContext (config N ℓ R hN hR c hc ctrl hctrl)) ↔ R.Ready := by
  have hd2 := two_le_dataWidth hN
  have hg : (data N R).CanGrow 1 := by simpa [ExtReg.CanGrow] using le_trans (by decide) hR.data
  have hcarry : ((data N R).grow 1).capacity = R.data - 1 := by
    rw [ExtReg.capacity_grow _ _ hg, data_capacity]
  have hww : 2 ≤ (work N ℓ R).width := by
    rw [work_width, workWidth]
    omega
  have hcw : 2 ≤ ((data N R).grow 1).width := by
    rw [dataCarry_width N R hR]
    omega
  have hsw : 2 ≤ (scratch N ℓ R).width := by
    rw [scratch_width, scratchWidth]
    omega
  constructor
  · intro h
    have h1 := (qftReserveOK_P₀_iff _).mp h.work hww
    have h2 := (qftReserveOK_P₀_iff _).mp h.dataCarry hcw
    have h3 := (qftReserveOK_P₀_iff _).mp h.scratch hsw
    change 2 ≤ (work N ℓ R).capacity at h1
    change 2 ≤ ((data N R).grow 1).capacity at h2
    change 2 ≤ (scratch N ℓ R).capacity at h3
    rw [work_capacity] at h1
    rw [hcarry] at h2
    rw [scratch_capacity] at h3
    exact ⟨by omega, h1, h3⟩
  · intro h
    exact P₀Capacity.of_capacity _ (by change 2 ≤ (work N ℓ R).capacity; simpa using h.work)
      (by change 3 ≤ (data N R).capacity; simpa using h.data)
      (by change 2 ≤ (scratch N ℓ R).capacity; simpa using h.scratch)

theorem p₀Capacity (hready : R.Ready) :
    P₀Capacity (configContext (config N ℓ R hN hR c hc ctrl hctrl)) :=
  p₀Capacity_iff.mpr hready

theorem work_pos : 0 < (configContext (config N ℓ R hN hR c hc ctrl hctrl)).work.width := by
  rw [configContext_work_width, workWidth]
  have := two_le_dataWidth hN
  omega

end Config

/-! ## ForShor's own premises on the layout -/

section ForShorPremises
variable (N ℓ : ℕ) (R : ReserveSizes)

/-- ForShor's `ShorWorkspaceIsolation` on the layout. -/
theorem shorWorkspaceIsolation :
    ShorWorkspaceIsolation (x N R) (work N ℓ R) (scratch N ℓ R) (flag N ℓ R) :=
  ⟨x_work_disjoint N ℓ R, x_scratch_disjoint N ℓ R, flag_not_x N ℓ R⟩

/-- ForShor's `ModExpLayout` on the layout: every exponent qubit fits one multiplication. -/
theorem modExpLayout : ModExpLayout (x N R).active (data N R) (work N ℓ R) (flag N ℓ R) := by
  intro i
  refine coreLayout (controlOutside_of_mem_x ?_)
  exact List.mem_append_left _ (List.get_mem _ _)

end ForShorPremises

/-- **`FullControlIsolated` from ForShor's premises**, for any configuration: a control that is
an exponent qubit of a register `x` satisfying `ShorWorkspaceIsolation` (with the configuration's
work, scratch and flag) is isolated; the rest is the configuration's `ModMulCoreLayout`, which is
`ModExpLayout` at that qubit. -/
theorem fullControlIsolated_of_isolation {η : ℝ} (cfg : ModMulConfig η) {xr : ExtReg}
    (hiso : ShorWorkspaceIsolation xr cfg.env.work cfg.env.scratch cfg.flag)
    (hmem : cfg.ctrl ∈ xr.ownedQubits) : FullControlIsolated (configContext cfg) :=
  fullControl_of_config cfg fun hs => hiso.exponent_scratch_disjoint hmem hs

/-! ## The two readouts' controls -/

/-- The coherent readout's `i`-th exponent control. -/
def coherentControl (N : ℕ) (R : ReserveSizes) (i : Fin (regSize (x N R).active)) : ℕ :=
  (x N R).active.get i

theorem coherentControl_outside {N ℓ : ℕ} {R : ReserveSizes} (i : Fin (regSize (x N R).active)) :
    ControlOutside N ℓ R (coherentControl N R i) :=
  controlOutside_of_mem_x (List.mem_append_left _ (List.get_mem _ _))

theorem x_active_pos {N : ℕ} (R : ReserveSizes) (hN : 1 < N) : 0 < regSize (x N R).active := by
  change 0 < (x N R).width
  rw [x_width, xWidth, Nat.log2_eq_log_two]
  exact Nat.log_pos Nat.one_lt_two (by nlinarith)

/-- The measured readout's recycled control: the first exponent qubit (ForShor's
`Readout.referenceControl`). -/
def firstControl (N : ℕ) (R : ReserveSizes) (hN : 1 < N) : ℕ :=
  (x N R).active.get ⟨0, x_active_pos R hN⟩

theorem firstControl_outside {N ℓ : ℕ} {R : ReserveSizes} (hN : 1 < N) :
    ControlOutside N ℓ R (firstControl N R hN) :=
  coherentControl_outside _

/-! ## Pools -/

section Pools
variable {N ℓ : ℕ} {R : ReserveSizes} {hN : 1 < N} {hR : R.Fits} {c : ℕ}
  {hc : Nat.Coprime c N} {ctrl : ℕ} {hctrl : ControlOutside N ℓ R ctrl}

/-- **Canonical pools on the layout.** `CorePools` always; with one more reserve qubit than each
pool, a width-only fit gives `CoreSitesFit`. -/
theorem canonicalPools_fit {L : PhaseProductLowerer} {nx nz : ℕ}
    (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths (dataWidth N) (workWidth N ℓ)
      (valuation (configContext (config N ℓ R hN hR c hc ctrl hctrl)))) nx nz) :
    let ctx := configContext (config N ℓ R hN hR c hc ctrl hctrl)
    CorePools ctx (canonicalPools ctx nx nz) ∧ CoreSitesFit L ctx (canonicalPools ctx nx nz) := by
  refine canonicalPools_coreSitesFit _ fullControlIsolated work_pos
    (configContext_valuation_le _) (by rw [configContext_data_capacity]; exact hx)
    (by rw [configContext_work_capacity]; exact hz) ?_
  rw [configContext_data_width, configContext_work_width]
  exact hfit

/-- Pools placed by `CorePools` are no larger than the reserves minus their first qubit. -/
theorem CorePools.size_le {ctx : ArithmeticContext} {pl : PolicyPools} (hpl : CorePools ctx pl) :
    regSize pl.X + 1 ≤ ctx.data.capacity ∧ regSize pl.Z + 1 ≤ ctx.work.capacity := by
  have hX := (List.Nodup.subperm pl.X.nodup hpl.1).length_le
  have hZ := (List.Nodup.subperm pl.Z.nodup hpl.2.1).length_le
  have hd := ctx.hworkspace.1
  have hw := ctx.hworkspace.2.1
  simp only [List.length_drop] at hX hZ
  change pl.X.qubits.length + 1 ≤ ctx.data.reserve.qubits.length ∧
    pl.Z.qubits.length + 1 ≤ ctx.work.reserve.qubits.length
  change 2 ≤ ctx.data.reserve.qubits.length at hd
  change 1 ≤ ctx.work.reserve.qubits.length at hw
  omega

/-- **Least reserves for a policy.** Under the width-only characterisation
`CoreSitesFit ↔ (nx ≤ |X| ∧ nz ≤ |Z|)` (lemma 14 at a fixed width list), some pools with
`CorePools ∧ CoreSitesFit` exist iff `nx + 1 ≤ R.data` and `nz + 1 ≤ R.work`. -/
theorem exists_corePools_fit_iff {L : PhaseProductLowerer} {nx nz : ℕ}
    (hchar : ∀ pl, CorePools (configContext (config N ℓ R hN hR c hc ctrl hctrl)) pl →
      (CoreSitesFit L (configContext (config N ℓ R hN hR c hc ctrl hctrl)) pl ↔
        nx ≤ regSize pl.X ∧ nz ≤ regSize pl.Z)) :
    (∃ pl, CorePools (configContext (config N ℓ R hN hR c hc ctrl hctrl)) pl ∧
        CoreSitesFit L (configContext (config N ℓ R hN hR c hc ctrl hctrl)) pl) ↔
      nx + 1 ≤ R.data ∧ nz + 1 ≤ R.work := by
  let ctx := configContext (config N ℓ R hN hR c hc ctrl hctrl)
  constructor
  · rintro ⟨pl, hpl, hfit⟩
    have hs := (hchar pl hpl).mp hfit
    have hc := CorePools.size_le hpl
    rw [configContext_data_capacity, configContext_work_capacity] at hc
    omega
  · intro ⟨hx, hz⟩
    have hpl := canonicalPools_corePools ctx fullControlIsolated work_pos nx nz
    refine ⟨_, hpl, (hchar _ hpl).mpr ?_⟩
    rw [regSize_canonicalPools_X ctx (by rw [configContext_data_capacity]; exact hx),
      regSize_canonicalPools_Z ctx (by rw [configContext_work_capacity]; exact hz)]
    exact ⟨le_rfl, le_rfl⟩

end Pools

/-! ## Reserves of ForShor's reference layouts -/

/-- Re-proof of ForShor's `qftReserveNeedOf_ge_two` (`Readout/LocalityReserve.lean`, not built
in this package). -/
theorem qftReserveNeedOf_ge_two (res : ℕ → ℕ → ℕ × ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ qftReserveNeedOf (qftWorkspaceNeedOf res) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [qftReserveNeedOf, qftWorkspaceNeedOf]
  dsimp only
  have h1 := le_max_left (1 + (res ((k + 2) / 2 + 1) (k + 2 - (k + 2) / 2 + 1)).1)
    (max (qftWorkspaceNeedOf res ((k + 2) / 2)).1
      (qftWorkspaceNeedOf res (k + 2 - (k + 2) / 2)).1)
  have h2 := le_max_left (1 + (res ((k + 2) / 2 + 1) (k + 2 - (k + 2) / 2 + 1)).2)
    (max (qftWorkspaceNeedOf res ((k + 2) / 2)).2
      (qftWorkspaceNeedOf res (k + 2 - (k + 2) / 2)).2)
  omega

/-- **Every ForShor reference layout is ready for the witness `P₀`**: for every layout policy,
instance and level, its reserves hold at least `(3, 2, 2)` (the QFT reserves of data with carry,
work and scratch are at least two). -/
theorem referenceReserves_ready (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : (referenceReserves L inst m).Ready := by
  have hN : 1 < inst.N := by have := inst.range; omega
  have hd := two_le_dataWidth hN
  have hq : ∀ n, 2 ≤ n → 2 ≤ qftReserveNeedOf (L.qftWorkspaceNeed) n := fun n hn =>
    qftReserveNeedOf_ge_two (L.need) hn
  have hwd : (Reference.widthShell (Reference.referenceDataWidth inst)).width = dataWidth inst.N :=
    Reference.width_widthShell _
  have hww : (Reference.widthShell (Reference.referenceWorkWidth inst m)).width =
      workWidth inst.N m := Reference.width_widthShell _
  have hsw : (Reference.widthShell (Reference.referenceScratchWidth inst m)).width =
      scratchWidth inst.N m := Reference.width_widthShell _
  refine ⟨?_, ?_, ?_⟩
  · change 3 ≤ max 2 (PhaseProductLowerer.Reference.referenceWorkspaceNeed L inst m).data
    unfold PhaseProductLowerer.Reference.referenceWorkspaceNeed shorWorkspaceNeedOf
    dsimp only
    rw [hwd]
    have := hq (dataWidth inst.N + 1) (by omega)
    omega
  · change 2 ≤ max 1 (PhaseProductLowerer.Reference.referenceWorkspaceNeed L inst m).auxiliary
    unfold PhaseProductLowerer.Reference.referenceWorkspaceNeed shorWorkspaceNeedOf
    dsimp only
    rw [hww]
    have := hq (workWidth inst.N m) (by unfold workWidth; omega)
    omega
  · change 2 ≤ max 1 (PhaseProductLowerer.Reference.referenceWorkspaceNeed L inst m).scratch
    unfold PhaseProductLowerer.Reference.referenceWorkspaceNeed shorWorkspaceNeedOf
    dsimp only
    rw [hsw]
    have := hq (scratchWidth inst.N m) (by unfold scratchWidth; omega)
    omega

end HybridLayout

#print axioms HybridLayout.allocateReferenceLayout_eq
#print axioms HybridLayout.config
#print axioms HybridLayout.factoringProfile
#print axioms HybridLayout.fullControlIsolated
#print axioms HybridLayout.p₀Capacity_iff
#print axioms HybridLayout.shorWorkspaceIsolation
#print axioms HybridLayout.modExpLayout
#print axioms HybridLayout.fullControlIsolated_of_isolation
#print axioms HybridLayout.canonicalPools_fit
#print axioms HybridLayout.exists_corePools_fit_iff
#print axioms HybridLayout.referenceReserves_ready

end Hybrid
