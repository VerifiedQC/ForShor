import ScratchFreeFrame
import PolicyReducedEval
import ApproxPolicyCore
import PolicyPeakCore

/-!
# A scratch-free specification of the policy core (adapter lemma 16)

ForShor's `ModMulConfig` / `ArithmeticContext` carry a comparator `scratch` register and its
`CmpLtNWWorkspace`; the existing correctness, error and peak theorems of the policy-taking core
are stated against `cfg.approxGate` (which uses that scratch) on `coreInputCode` (which asks the
scratch to be zero), and `P₀Capacity` asks two scratch reserve bits. The core itself never touches
the scratch (`hybridCoreWith_excludes_scratch`).

Here everything is restated on a `ScratchFreeConfig`: modulus, multiplier, data, work, control and
flag with their layout facts, and no scratch register anywhere.

* `ScratchFreeConfig.inputCode`: legal residue on `data.active`, zero carry/compiler reserve, zero
  work, zero flag; every other qubit arbitrary (no scratch clause).
* `ScratchFreeConfig.approxSpec`: ForShor's Algorithm 1 on data/work/control/flag, built without a
  scratch register: ForShor's own Gates for Steps 1, 2, 5, the basis maps `cmpGeConstBasis` /
  `csubConstBasis` (Step 3, the semantics ForShor's model gives `CmpGeConst`/`CSubConst`, which
  ignores the scratch operand) and the basis map of `eval_cmp_lt_nw_ket` (Step 4).
  `ScratchFreeConfig.idealSpec`: ForShor's `Gate.idealCtrlModMul` (already scratch-free).
* Bridge: `ScratchFreeConfig.withGhost` builds a `ModMulConfig` from a ghost scratch on any
  qubits (`ghostAbove`: fresh qubits above every named one, with the two reserve bits P₀Lowerer's Step 4
  leaf QFT needs). `approxSpec_eq_approxGate` / `approxSpec_reduced`: on the ghost's core input
  code the spec IS `approxGate` of the ghost config (and its reduced action), for every ghost.
* `core_eval`, `approxSpec_error`, `approxCore_error`, `core_peak` (+ `core_after`,
  `core_wellFormed`, `base_card`), `core_reduced`: the restated lemmas 7, 8, 12, 9 with no scratch
  in any statement. Premises: `Profile`, `Pools`, `SitesFit`, `ApproxFit`, `LeafCapacity`
  (P₀Lowerer's leaf-QFT reserve on work and carry; the scratch part of `P₀Capacity` is supplied by the
  ghost). `FullControlIsolated` restricted to the scratch-free registers is already part of
  ForShor's `ModMulCoreLayout`, so it is no premise.
* Compatibility: `ofModMul` forgets the scratch of a `ModMulConfig`, `scratchOf` keeps it as a
  ghost (`withGhost_ofModMul`); `premises_iff`; the old lemmas 7, 8, 12 are re-derived from the
  new ones (`hybridCoreWith_eval_of_scratchFree`, `approxHybridCoreWith_error_of_scratchFree`,
  `hybridCoreWith_peak_of_scratchFree`).

The extension from the ghost-clean states to arbitrary spectator values is `Frame.eq_of_clean` /
`Frame.norm_le_of_clean` (`ScratchFreeFrame.lean`); the proofs choose a ghost above every qubit
the emitted core and the specification name. The N = 3 smoke check is `ScratchFreeFixture.lean`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-- One controlled modular multiplication without any comparator scratch register. -/
structure ScratchFreeConfig (η : ℝ) where
  N : ℕ
  data : ExtReg
  work : ExtReg
  c : ℕ
  flag : ℕ
  ctrl : ℕ
  modulus_gt_one : 1 < N
  data_capacity : N ≤ ASize data.active
  precision : Algorithm1Precision η data.active work.active
  circuit_workspace : ModMulCircuitWorkspaceOK data work
  coprime : Nat.Coprime c N
  layout : ModMulCoreLayout data work flag ctrl

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η)

/-! ## Named qubits and layout facts -/

def dataTop : ℕ := sf.data.reserve.qubits[0]!
def step4Helper : ℕ := sf.work.reserve.qubits[0]!
def step3Helper : ℕ := sf.work.active.qubits[0]!
def valuation : ℕ := valuationFuel sf.data.width sf.N
def oddPart : ℕ := sf.N / 2 ^ sf.valuation
def splitIndex : ℕ := sf.work.width - sf.valuation
def k5 : ℕ := step5Constant sf.c sf.N

/-- The strictly fitting factoring profile (`FactoringProfile` without a context). -/
def Profile : Prop := 2 ≤ sf.data.width ∧ sf.N < ASize sf.data.active

private theorem first_mem (xs : List ℕ) (h : 0 < xs.length) : xs[0]! ∈ xs := by
  rw [getElem!_pos xs 0 h]
  exact List.getElem_mem h

theorem dataTop_mem : sf.dataTop ∈ sf.data.reserve.qubits := by
  apply first_mem
  have h := sf.circuit_workspace.1
  change 2 ≤ sf.data.reserve.qubits.length at h
  omega

theorem step4Helper_mem : sf.step4Helper ∈ sf.work.reserve.qubits :=
  first_mem _ sf.circuit_workspace.2.1

theorem data_le_work : sf.data.width ≤ sf.work.width := by
  have he := sf.precision.2.2
  change sf.work.width = sf.data.width + algorithm1ExtraBits η at he
  omega

theorem step3Helper_mem (profile : sf.Profile) : sf.step3Helper ∈ sf.work.active.qubits := by
  apply first_mem
  have := profile.1
  have := sf.data_le_work
  change 0 < sf.work.width
  omega

private theorem lowHigh_append :
    (sf.work.active.take sf.splitIndex).qubits ++ (sf.work.active.drop sf.splitIndex).qubits =
      sf.work.active.qubits := List.take_append_drop _ _

private theorem owned_laws :
    sf.flag ≠ sf.dataTop ∧ sf.flag ≠ sf.step4Helper ∧ sf.flag ∉ sf.work.active.qubits ∧
    sf.flag ∉ sf.data.active.qubits ∧
    sf.dataTop ≠ sf.step4Helper ∧ sf.dataTop ∉ sf.work.active.qubits ∧
    sf.dataTop ∉ sf.data.active.qubits ∧ sf.step4Helper ∉ sf.work.active.qubits ∧
    sf.step4Helper ∉ sf.data.active.qubits ∧
    sf.work.active.qubits.Disjoint sf.data.active.qubits := by
  have hD : ∀ {q}, q ∈ sf.data.ownedQubits → q ≠ sf.flag := fun hq he => sf.layout.2.1 (he ▸ hq)
  have hW : ∀ {q}, q ∈ sf.work.ownedQubits → q ≠ sf.flag := fun hq he => sf.layout.2.2.1 (he ▸ hq)
  have hdis := sf.circuit_workspace.2.2
  have hd := sf.dataTop_mem
  have hw := sf.step4Helper_mem
  refine ⟨(hD (List.mem_append_right _ hd)).symm, (hW (List.mem_append_right _ hw)).symm,
    fun h => hW (List.mem_append_left _ h) rfl, fun h => hD (List.mem_append_left _ h) rfl,
    ?_, ?_, fun h => sf.data.active_reserve_disjoint h hd,
    fun h => sf.work.active_reserve_disjoint h hw, ?_, ?_⟩
  · intro he
    exact hdis (List.mem_append_right _ hd) (he ▸ List.mem_append_right _ hw)
  · intro h
    exact hdis (List.mem_append_right _ hd) (List.mem_append_left _ h)
  · intro h
    exact hdis (List.mem_append_left _ h) (List.mem_append_right _ hw)
  · intro q hq hd'
    exact hdis (List.mem_append_left _ hd') (List.mem_append_left _ hq)

/-- The streamed comparator's layout (`coreLayout` without a context). -/
def streamLayout : Layout where
  lowWork := sf.work.active.take sf.splitIndex
  highWork := sf.work.active.drop sf.splitIndex
  data := sf.data.active
  top := sf.dataTop
  helper := sf.step4Helper
  flag := sf.flag
  distinct := by
    rw [lowHigh_append]
    obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := sf.owned_laws
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩
    · simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a,b,c,d⟩
    · simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨e,f,g⟩
    · simp only [List.mem_append, not_or]; exact ⟨h,i⟩
    · exact List.Nodup.append sf.work.active.nodup sf.data.active.nodup j

/-- Step 3's layout (`coreStep3Layout` without a context). -/
theorem step3Layout (profile : sf.Profile) :
    Step3.Layout (sf.data.grow 1).active sf.step3Helper sf.flag := by
  have hhelper := sf.step3Helper_mem profile
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    exact sf.circuit_workspace.dataCarry_work_disjoint
      (List.mem_append_left _ hq) (List.mem_append_left _ hhelper)
  · intro hq
    have ho : sf.flag ∈ (sf.data.grow 1).ownedQubits := List.mem_append_left _ hq
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact sf.layout.2.1 ho
  · intro h
    exact sf.layout.2.2.1 (h ▸ List.mem_append_left _ hhelper)

/-! ## The policy roots, the cores, pools and fits -/

/-- The three policy roots (`PolicyPhases` without a context). -/
structure Phases (L : PhaseProductLowerer) (pl : PolicyPools) where
  load : PolicyRoot L sf.data.active sf.work.active (some sf.ctrl) (step1Coefficient sf.c sf.N) pl
  subtract : PolicyRoot L sf.work.active (sf.data.grow 1).active none
    (step2Coefficient sf.N sf.data sf.work) pl
  unload : PolicyRoot L (sf.data.grow 1).active sf.work.active (some sf.ctrl)
    (step5Coefficient sf.k5 sf.N) pl

/-- **The scratch-free policy core** (`hybridCoreWithFor` without a context). -/
def core (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools) (r : sf.Phases L pl) :
    LowGate :=
  policyStep1 (policyMiddle L pl) sf.c sf.N sf.ctrl sf.data sf.work sf.circuit_workspace r.load ;;
  policyStep2 (policyMiddle L pl) sf.N sf.data sf.work sf.circuit_workspace r.subtract ;;
  Step3.step3 (policyMiddle L pl) (sf.step3Layout profile) sf.N ;;
  streamedComparator (policyMiddle L pl) sf.streamLayout sf.oddPart ;;
  policyStep5 (policyMiddle L pl) sf.k5 sf.N sf.ctrl sf.data sf.work sf.circuit_workspace r.unload

/-- **The scratch-free approximate policy core** (`approxHybridCoreWithFor` without a context). -/
def approxCore (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (r : sf.Phases L pl) (t1 t2 t5 : ℕ) : LowGate :=
  approxPolicyLoad (policyMiddle L pl) t1 r.load ;;
  approxPolicyStep2 (policyMiddle L pl) t2 r.subtract ;;
  Step3.step3 (policyMiddle L pl) (sf.step3Layout profile) sf.N ;;
  streamedComparator (policyMiddle L pl) sf.streamLayout sf.oddPart ;;
  (approxPolicyLoad (policyMiddle L pl) t5 r.unload).adj

/-- The pools sit in `data.reserve.drop 1` (x) and `work.reserve.drop 1` (z), off every live bit
(`CorePools` without a context). -/
def Pools (pl : PolicyPools) : Prop :=
  (∀ q ∈ pl.X.qubits, q ∈ sf.data.reserve.qubits.drop 1) ∧
  (∀ q ∈ pl.Z.qubits, q ∈ sf.work.reserve.qubits.drop 1) ∧
  (∀ q ∈ pl.X.qubits ++ pl.Z.qubits,
    q ≠ sf.dataTop ∧ q ≠ sf.step4Helper ∧ q ≠ sf.step3Helper ∧ q ≠ sf.flag ∧
      q ≠ sf.ctrl ∧ q ∉ sf.data.active.qubits ∧ q ∉ sf.work.active.qubits)

instance (pl : PolicyPools) : Decidable (sf.Pools pl) := by
  unfold Pools
  infer_instance

/-- Step 3's comparison register. -/
def wideReg : Reg := mkReg ((sf.data.grow 1).active.qubits ++ [sf.step3Helper])

/-- Every policy site of the core (`coreSites` without a context). -/
def sites : Sites :=
  [(sf.data.active, sf.work.active), (sf.work.active, (sf.data.grow 1).active),
    ((sf.data.grow 1).active, sf.work.active)] ++
  (ctSplits sf.work.active ++ ctSplits (sf.data.grow 1).active ++
    step3Sites sf.wideReg (sf.data.grow 1).active sf.flag ++ streamSites sf.streamLayout ++
    ctSplits sf.work.active)

/-- `L`'s products fit the pools at every policy site (`CoreSitesFit` without a context). -/
def SitesFit (L : PhaseProductLowerer) (pl : PolicyPools) : Prop :=
  ∀ p ∈ sf.sites, PoolFit L pl p.1 p.2

instance (L : PhaseProductLowerer) (pl : PolicyPools) : Decidable (sf.SitesFit L pl) := by
  unfold SitesFit
  infer_instance

/-- Fit at the retained terms of the approximate CTs (`ApproxSitesFit` without a context). -/
def ApproxFit (L : PhaseProductLowerer) (pl : PolicyPools) (t1 t2 t5 : ℕ) : Prop :=
  ∀ p ∈ approxSplits t1 sf.work.active ++ approxSplits t2 (sf.data.grow 1).active ++
    approxSplits t5 sf.work.active, PoolFit L pl p.1 p.2

instance (L : PhaseProductLowerer) (pl : PolicyPools) (t1 t2 t5 : ℕ) :
    Decidable (sf.ApproxFit L pl t1 t2 t5) := by
  unfold ApproxFit
  infer_instance

/-- The empty-band readiness witness's leaf-QFT reserve on the work and carry registers: the
scratch-free part of `P₀Capacity`. Its scratch part (two reserve bits for the Step 4 QFT of
ForShor's reference `coreGate`) is supplied by the ghost. -/
structure LeafCapacity : Prop where
  work : Policy.QFTReserveOK P₀ sf.work
  dataCarry : Policy.QFTReserveOK P₀ (sf.data.grow 1)

/-- The live set the core starts from and returns to (`hybridBase` without a context). -/
def base : Finset ℕ :=
  insert sf.ctrl (insert sf.flag (regQubitSet sf.data.active ∪ {sf.dataTop} ∪
    regQubitSet sf.work.active ∪ {sf.step4Helper}))

/-! ## The scratch-free input code and specification -/

/-- Zero at the input: the data reserve (carry and compiler bits), all of work, the flag. -/
def entryZero : List ℕ := sf.data.reserve.qubits ++ sf.work.ownedQubits ++ [sf.flag]

def BasisInput (b : Model.ModelBasis) : Prop :=
  Model.mToNat sf.data.active b < sf.N ∧ ∀ q ∈ sf.entryZero, b q = false

/-- **The scratch-free input code**: arbitrary joint superpositions over legal residues, the
control and every other qubit. -/
noncomputable def inputCode : Submodule ℂ Model.State :=
  Submodule.span ℂ {ψ | ∃ b, sf.BasisInput b ∧ ψ = Model.ket b}

/-- Algorithm 1 Step 1 (ForShor's `step1`; no scratch operand). -/
abbrev U1 : Gate := Shor.step1 sf.c sf.N sf.ctrl sf.data sf.work sf.circuit_workspace
/-- Algorithm 1 Step 2 (ForShor's `step2`). -/
abbrev U2 : Gate := Shor.step2 sf.N sf.data sf.work sf.circuit_workspace
/-- Algorithm 1 Step 5 (ForShor's `step5`). -/
abbrev U5 : Gate := Shor.step5 sf.k5 sf.N sf.ctrl sf.data sf.work sf.circuit_workspace

/-- Algorithm 1 Step 3 on basis states: compare the carry-extended data with `N` into the flag,
then conditionally subtract `N` (ForShor's `cmpGeConstBasis`, `csubConstBasis`). -/
noncomputable def step3Map : Model.State ≃ₗᵢ[ℂ] Model.State :=
  (Model.permLift (Model.cmpGeConstPerm sf.N (sf.data.grow 1).active sf.flag)).trans
    (Model.permLift (Model.csubConstPerm sf.N (sf.data.grow 1).active sf.flag))

/-- Algorithm 1 Step 4 on basis states: flip the flag iff `dataCarry · 2^|work| < N · work`
(the right side of ForShor's `eval_cmp_lt_nw_ket`). -/
def step4Basis (b : Model.ModelBasis) : Model.ModelBasis :=
  RegEncoding.writeNat (qubitReg sf.flag)
    (if RegEncoding.bit sf.flag b then
      if RegEncoding.toNat (sf.data.grow 1).active b * ASize sf.work.active <
          sf.N * RegEncoding.toNat sf.work.active b then 0 else 1
    else
      if RegEncoding.toNat (sf.data.grow 1).active b * ASize sf.work.active <
          sf.N * RegEncoding.toNat sf.work.active b then 1 else 0)
    b

noncomputable def step4Map : Model.State →ₗ[ℂ] Model.State :=
  Finsupp.lmapDomain ℂ ℂ sf.step4Basis

/-- **The scratch-free specification of the core's action**: ForShor's approximate Algorithm 1 on
data, work, control and flag. No scratch register occurs. -/
noncomputable def approxSpec : Model.State →ₗ[ℂ] Model.State :=
  (Model.evalG sf.U5).toLinearMap ∘ₗ sf.step4Map ∘ₗ sf.step3Map.toLinearMap ∘ₗ
    (Model.evalG sf.U2).toLinearMap ∘ₗ (Model.evalG sf.U1).toLinearMap

/-- The ideal controlled multiplier (ForShor's `Gate.idealCtrlModMul`; `ModMulConfig.idealGate`
never mentioned the scratch). -/
def idealGate : Gate := Gate.idealCtrlModMul sf.c sf.N sf.data.active sf.ctrl

noncomputable def idealSpec : Model.State →ₗ[ℂ] Model.State :=
  (Model.evalG sf.idealGate).toLinearMap

/-- Step 3's basis map is ForShor's `step3` with any scratch operand: ForShor's model evaluates
`CmpGeConst`/`CSubConst` without reading it. -/
theorem step3Map_eq (s : ExtReg) :
    Model.evalG (Shor.step3 sf.N (sf.data.grow 1) s sf.flag) = sf.step3Map := rfl

/-! ## Ghost scratch registers -/

/-- Any scratch register with ForShor's Step-4 workspace facts. -/
structure GhostScratch where
  scratch : ExtReg
  step4_workspace : CmpLtNWWorkspace sf.N (sf.data.grow 1) sf.work scratch sf.flag

/-- The `ModMulConfig` of `sf` with the ghost scratch `g`. -/
def withGhost (g : sf.GhostScratch) : ModMulConfig η where
  env :=
    { N := sf.N, data := sf.data, work := sf.work, scratch := g.scratch
      modulus_gt_one := sf.modulus_gt_one, data_capacity := sf.data_capacity
      precision := sf.precision, circuit_workspace := sf.circuit_workspace }
  c := sf.c
  flag := sf.flag
  ctrl := sf.ctrl
  coprime := sf.coprime
  layout := sf.layout
  step4_workspace := g.step4_workspace

abbrev ghostCtx (g : sf.GhostScratch) : ArithmeticContext := configContext (sf.withGhost g)

/-- The qubits `sf` names. -/
def named : Finset ℕ := (sf.data.ownedQubits ++ sf.work.ownedQubits ++ [sf.ctrl, sf.flag]).toFinset

theorem mem_named_data {q : ℕ} (h : q ∈ sf.data.ownedQubits) : q ∈ sf.named := by
  simp [named, h]

theorem mem_named_work {q : ℕ} (h : q ∈ sf.work.ownedQubits) : q ∈ sf.named := by
  simp [named, h]

theorem ctrl_mem_named : sf.ctrl ∈ sf.named := by simp [named]

theorem flag_mem_named : sf.flag ∈ sf.named := by simp [named]

/-- First fresh index above `A` and every named qubit. -/
def ghostBase (A : Finset ℕ) : ℕ := (A ∪ sf.named).sup id + 1

theorem lt_ghostBase {A : Finset ℕ} {a : ℕ} (h : a ∈ A ∪ sf.named) : a < sf.ghostBase A :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

/-- The ghost width: ForShor's `cmpLtNWWidth`. -/
abbrev ghostWidth : ℕ := cmpLtNWWidth sf.N (sf.data.grow 1).active sf.work.active

/-- A fresh scratch register above `A`: `cmpLtNWWidth` active bits and two reserve bits. -/
def ghostReg (A : Finset ℕ) : ExtReg :=
  ExtReg.withReserve ⟨List.range' (sf.ghostBase A) sf.ghostWidth, List.nodup_range'⟩
    ⟨List.range' (sf.ghostBase A + sf.ghostWidth) 2, List.nodup_range'⟩ (by
      intro q h1 h2
      simp only [List.mem_range'_1] at h1 h2
      omega)

theorem ghostReg_ge {A : Finset ℕ} {q : ℕ} (h : q ∈ (sf.ghostReg A).ownedQubits) :
    sf.ghostBase A ≤ q := by
  simp only [ghostReg, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append,
    List.mem_range'_1] at h
  omega

theorem ghostReg_fresh {A : Finset ℕ} {q a : ℕ} (h : q ∈ (sf.ghostReg A).ownedQubits)
    (ha : a ∈ A ∪ sf.named) : a ≠ q := by
  have := sf.lt_ghostBase ha
  have := sf.ghostReg_ge h
  omega

private theorem ghost_disj {A : Finset ℕ} {l l' : List ℕ} (hl : ∀ a ∈ l, a ∈ sf.named)
    (hl' : ∀ q ∈ l', q ∈ (sf.ghostReg A).ownedQubits) : l.Disjoint l' := by
  intro a ha hq
  exact sf.ghostReg_fresh (hl' a hq) (Finset.mem_union_right _ (hl a ha)) rfl

private theorem mem_owned_active {e : ExtReg} {q : ℕ} (h : q ∈ e.active.qubits) :
    q ∈ e.ownedQubits := List.mem_append_left _ h

private theorem mem_owned_reserve {e : ExtReg} {q : ℕ} (h : q ∈ e.reserve.qubits) :
    q ∈ e.ownedQubits := List.mem_append_right _ h

/-- ForShor's Step-4 workspace on the fresh ghost above `A`. -/
def ghostWorkspace (A : Finset ℕ) :
    CmpLtNWWorkspace sf.N (sf.data.grow 1) sf.work (sf.ghostReg A) sf.flag where
  data_can_grow := sf.circuit_workspace.dataCarry_canGrow_one
  mulWorkspace :=
    { xReserve := sf.work.reserve
      zReserve := (sf.ghostReg A).reserve
      x_can_grow := sf.circuit_workspace.2.1
      z_can_grow := by simp [ghostReg, ExtReg.withReserve, regSize, Reg.width]
      xz_disjoint := sf.ghost_disj (fun _ h => sf.mem_named_work (mem_owned_active h))
        (fun _ h => mem_owned_active h)
      x_reserve_disjoint := sf.work.active_reserve_disjoint
      z_reserve_disjoint := (sf.ghostReg A).active_reserve_disjoint
      xReserve_not_z := sf.ghost_disj (fun _ h => sf.mem_named_work (mem_owned_reserve h))
        (fun _ h => mem_owned_active h)
      zReserve_not_x := List.disjoint_comm.mp
        (sf.ghost_disj (fun _ h => sf.mem_named_work (mem_owned_active h))
          (fun _ h => mem_owned_reserve h))
      reserve_disjoint := sf.ghost_disj (fun _ h => sf.mem_named_work (mem_owned_reserve h))
        (fun _ h => mem_owned_reserve h) }
  mul_xReserve_eq := rfl
  mul_zReserve_eq := rfl
  data_work_disjoint := sf.circuit_workspace.dataCarry_work_disjoint
  data_scratch_disjoint := by
    rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow]
    exact sf.ghost_disj (fun _ h => sf.mem_named_data h) (fun _ h => h)
  work_scratch_disjoint := sf.ghost_disj (fun _ h => sf.mem_named_work h) (fun _ h => h)
  flag_not_data := by
    rw [Gate.ExtReg.ownedQubits_grow]
    exact sf.layout.2.1
  flag_not_work := sf.layout.2.2.1
  flag_not_scratch := fun h => sf.ghostReg_fresh h (Finset.mem_union_right _ sf.flag_mem_named) rfl
  scratch_width := by simp [ghostReg, ExtReg.withReserve, regSize, Reg.width, ghostWidth]

/-- A ghost scratch on fresh qubits above `A` and above every qubit `sf` names. -/
def ghostAbove (A : Finset ℕ) : sf.GhostScratch := ⟨sf.ghostReg A, sf.ghostWorkspace A⟩

theorem ghostAbove_fresh {A : Finset ℕ} {q : ℕ} (h : q ∈ (sf.ghostAbove A).scratch.ownedQubits) :
    q ∉ A ∧ q ∉ sf.named := by
  refine ⟨fun ha => sf.ghostReg_fresh h (Finset.mem_union_left _ ha) rfl,
    fun ha => sf.ghostReg_fresh h (Finset.mem_union_right _ ha) rfl⟩

theorem ghostAbove_capacity (A : Finset ℕ) : 2 ≤ (sf.ghostAbove A).scratch.capacity := by
  simp [ghostAbove, ghostReg, ExtReg.withReserve, ExtReg.capacity, regSize, Reg.width]

/-- The ghost above `A` isolates the control (`FullControlIsolated` holds). -/
theorem ghostAbove_iso (A : Finset ℕ) : FullControlIsolated (sf.ghostCtx (sf.ghostAbove A)) :=
  ⟨sf.layout.2.2.2.1, sf.layout.2.2.2.2.1,
    fun h => sf.ghostReg_fresh h (Finset.mem_union_right _ sf.ctrl_mem_named) rfl,
    sf.layout.2.2.2.2.2⟩

/-- With the leaf capacity on work and carry, the ghost above `A` gives `P₀Capacity`. -/
theorem ghostAbove_P₀Capacity (hcap : sf.LeafCapacity) (A : Finset ℕ) :
    Hybrid.P₀Capacity (sf.ghostCtx (sf.ghostAbove A)) :=
  ⟨hcap.work, hcap.dataCarry, (qftReserveOK_P₀_iff _).mpr fun _ => sf.ghostAbove_capacity A⟩

/-! ## Everything above is the old object at every ghost -/

section Agree
variable (g : sf.GhostScratch) {L : PhaseProductLowerer} {pl : PolicyPools}

/-- The roots of `sf`, as the roots of the ghost context. -/
def Phases.toPolicy {sf : ScratchFreeConfig η} (r : sf.Phases L pl) (g : sf.GhostScratch) :
    PolicyPhases L (sf.ghostCtx g) pl :=
  ⟨r.load, r.subtract, r.unload⟩

theorem profile_iff : sf.Profile ↔ FactoringProfile (sf.ghostCtx g) := Iff.rfl

theorem pools_iff : sf.Pools pl ↔ CorePools (sf.ghostCtx g) pl := Iff.rfl

theorem sitesFit_iff : sf.SitesFit L pl ↔ CoreSitesFit L (sf.ghostCtx g) pl := Iff.rfl

theorem approxFit_iff (t1 t2 t5 : ℕ) :
    sf.ApproxFit L pl t1 t2 t5 ↔ ApproxSitesFit L (sf.ghostCtx g) pl t1 t2 t5 := Iff.rfl

theorem base_eq : sf.base = hybridBase (configContext (sf.withGhost g)) := rfl

theorem valuation_eq : sf.valuation = Hybrid.valuation (sf.ghostCtx g) := rfl

theorem core_eq (profile : sf.Profile) (r : sf.Phases L pl) :
    sf.core L profile pl r = hybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g) := rfl

theorem approxCore_eq (profile : sf.Profile) (r : sf.Phases L pl) (t1 t2 t5 : ℕ) :
    sf.approxCore L profile pl r t1 t2 t5 =
      approxHybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g) t1 t2 t5 := rfl

theorem idealGate_eq : sf.idealGate = (sf.withGhost g).idealGate := rfl

end Agree

/-! ## The roots from the fit -/

private theorem not_mem_append' {c : ℕ} {a b : List ℕ} (ha : c ∉ a) (hb : c ∉ b) : c ∉ a ++ b :=
  fun h => (List.mem_append.mp h).elim ha hb

section Roots
variable {sf} {L : PhaseProductLowerer} {pl : PolicyPools}

theorem Pools.ctrl_not_X (hpl : sf.Pools pl) : sf.ctrl ∉ pl.X.qubits :=
  fun h => (hpl.2.2 _ (List.mem_append_left _ h)).2.2.2.2.1 rfl

theorem Pools.ctrl_not_Z (hpl : sf.Pools pl) : sf.ctrl ∉ pl.Z.qubits :=
  fun h => (hpl.2.2 _ (List.mem_append_right _ h)).2.2.2.2.1 rfl

theorem ctrl_not_dataCarry : sf.ctrl ∉ (sf.data.grow 1).active.qubits := by
  intro h
  have ho : sf.ctrl ∈ (sf.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at ho
  exact sf.layout.2.2.2.1 ho

/-- The three policy roots built from the pools and the site fit (`PolicyPhases.ofFit` without a
context; the control's isolation is part of the layout). -/
def Phases.ofFit (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) : sf.Phases L pl where
  load := PolicyRoot.ofFit (hfit (sf.data.active, sf.work.active) (by simp [sites]))
      (some sf.ctrl) fun c hc => by
    cases hc
    exact ⟨not_mem_append' (fun h => sf.layout.2.2.2.1 (List.mem_append_left _ h)) hpl.ctrl_not_X,
      not_mem_append' (fun h => sf.layout.2.2.2.2.1 (List.mem_append_left _ h)) hpl.ctrl_not_Z⟩
  subtract := PolicyRoot.ofFit (hfit (sf.work.active, (sf.data.grow 1).active) (by simp [sites]))
    none fun _ hc => nomatch hc
  unload := PolicyRoot.ofFit (hfit ((sf.data.grow 1).active, sf.work.active) (by simp [sites]))
      (some sf.ctrl) fun c hc => by
    cases hc
    exact ⟨not_mem_append' sf.ctrl_not_dataCarry hpl.ctrl_not_X,
      not_mem_append' (fun h => sf.layout.2.2.2.2.1 (List.mem_append_left _ h)) hpl.ctrl_not_Z⟩

instance : Subsingleton (sf.Phases L pl) where
  allEq r₁ r₂ := by
    obtain ⟨l₁, s₁, u₁⟩ := r₁
    obtain ⟨l₂, s₂, u₂⟩ := r₂
    rw [Subsingleton.elim l₁ l₂, Subsingleton.elim s₁ s₂, Subsingleton.elim u₁ u₂]

end Roots

/-! ## Codes -/

theorem inputCode_eq : sf.inputCode = retainedCode sf.BasisInput := rfl

theorem entryZero_named {q : ℕ} (h : q ∈ sf.entryZero) : q ∈ sf.named := by
  simp only [entryZero, List.mem_append, List.mem_singleton] at h
  rcases h with (h | h) | rfl
  · exact sf.mem_named_data (List.mem_append_right _ h)
  · exact sf.mem_named_work h
  · exact sf.flag_mem_named

/-- The ghost's core input code is the scratch-free code with the ghost zero. -/
theorem coreBasisInput_iff (g : sf.GhostScratch) (b : Model.ModelBasis) :
    CoreBasisInput (sf.ghostCtx g) b ↔
      sf.BasisInput b ∧ ∀ q ∈ g.scratch.ownedQubits, b q = false := by
  change (_ ∧ ∀ q ∈ sf.data.reserve.qubits ++ sf.work.ownedQubits ++ g.scratch.ownedQubits ++
    [sf.flag], b q = false) ↔ (_ ∧ ∀ q ∈ sf.entryZero, b q = false) ∧ _
  simp only [entryZero, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun q hq => h2 q (by tauto)⟩, fun q hq => h2 q (by tauto)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun q hq => ?_⟩
    rcases hq with ((hq | hq) | hq) | hq
    · exact h2 q (Or.inl (Or.inl hq))
    · exact h2 q (Or.inl (Or.inr hq))
    · exact h3 q hq
    · exact h2 q (Or.inr hq)

theorem coreInputCode_eq (g : sf.GhostScratch) :
    coreInputCode (sf.ghostCtx g) =
      retainedCode (fun b => sf.BasisInput b ∧ ∀ q ∈ g.scratch.ownedQubits, b q = false) := by
  change retainedCode (CoreBasisInput (sf.ghostCtx g)) = _
  congr 1
  funext b
  exact propext (sf.coreBasisInput_iff g b)

theorem coreInputCode_le (g : sf.GhostScratch) : coreInputCode (sf.ghostCtx g) ≤ sf.inputCode := by
  rw [coreInputCode_eq]
  exact Frame.retainedCode_mono fun b hb => hb.1

theorem inputCode_le_pools {pl : PolicyPools} (hpl : sf.Pools pl) :
    sf.inputCode ≤ retainedCode pl.code := by
  refine Frame.retainedCode_mono fun b hb q hq => hb.2 q ?_
  simp only [entryZero, ExtReg.ownedQubits, List.mem_append]
  rcases List.mem_append.mp hq with h | h
  · exact Or.inl (Or.inl (List.mem_of_mem_drop (hpl.1 q h)))
  · exact Or.inl (Or.inr (Or.inr (List.mem_of_mem_drop (hpl.2.1 q h))))

/-! ## The specification is the ghost config's `approxGate` (bridge) -/

/-- Copy of `HybridCore.lean`'s private `clean_step4_code`. -/
private theorem clean_step4_code' (x data work scratch : ExtReg)
    (hx : x.OwnedDisjoint scratch) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x data work scratch hx ψ) :
    ψ ∈ retainedCode (Step4Input (data.grow 1) work scratch) := by
  let S := retainedCode (Step4Input (data.grow 1) work scratch)
  refine ThreeRegsCleanState.rec' (qs := Model.qs) (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) h
  intro b hs hd hw
  apply Submodule.subset_span
  refine ⟨b, ?_, rfl⟩
  have hmain := (read_zero_iff _ b).mp hs
  have hscratch : ∀ q ∈ scratch.ownedQubits, b q = false := by
    intro q hq
    exact hmain q (List.mem_append_right _ hq)
  refine ⟨(read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_,
    (read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_⟩
  · intro q hq
    exact (read_zero_iff _ b).mp hd q (List.mem_of_mem_take hq)
  · intro q hq
    exact (read_zero_iff _ b).mp hw q (List.mem_of_mem_take hq)
  · intro q hq
    exact hscratch q (List.mem_append_left _ hq)
  · intro q hq
    exact hscratch q (List.mem_append_right _ (List.mem_of_mem_take hq))

theorem step4Map_ket (b : Model.ModelBasis) :
    sf.step4Map (Model.ket b) = Model.ket (sf.step4Basis b) := by
  simp [step4Map, Model.ket, Finsupp.mapDomain_single]

theorem step4Map_eq_on (g : sf.GhostScratch) {ψ : Model.State}
    (h : ψ ∈ retainedCode (Step4Input (sf.data.grow 1) sf.work g.scratch)) :
    sf.step4Map ψ = Model.qs.eval (coreU4 (sf.ghostCtx g)) ψ := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, ⟨hd, hw, hz, hs⟩, rfl⟩ := hm
    rw [step4Map_ket]
    exact (eval_cmp_lt_nw_ket (qs := Model.qs) sf.N (sf.data.grow 1) sf.work g.scratch sf.flag
      g.step4_workspace b hd hw hz hs).symm
  | zero => rw [map_zero]; exact (map_zero (Model.evalG (coreU4 (sf.ghostCtx g)))).symm
  | add _ _ _ _ ih ih' =>
    rw [map_add, ih, ih']
    exact (map_add (Model.evalG (coreU4 (sf.ghostCtx g))) _ _).symm
  | smul a _ _ ih =>
    rw [map_smul, ih]
    exact (map_smul (Model.evalG (coreU4 (sf.ghostCtx g))) a _).symm

set_option maxRecDepth 8192 in
/-- **Bridge (lemma 16).** On the core input code of any ghost (the scratch-free code with the
ghost zero), the scratch-free specification is ForShor's `approxGate` of the ghost config. -/
theorem approxSpec_eq_approxGate (g : sf.GhostScratch)
    (hcap : Hybrid.P₀Capacity (sf.ghostCtx g)) (iso : FullControlIsolated (sf.ghostCtx g))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (sf.ghostCtx g)) :
    sf.approxSpec ψ = Model.qs.eval (sf.withGhost g).approxGate ψ := by
  have hw := gateWorkspaceOK_P₀ (sf.withGhost g) hcap
  obtain ⟨-, -, -, h3, -⟩ := reached_core_codes_full (sf.withGhost g) iso hw hψ
  have h4 := sf.step4Map_eq_on g (clean_step4_code' _ _ _ _ _ h3)
  have e : sf.approxSpec ψ = Model.evalG sf.U5 (sf.step4Map
      (Model.qs.eval (coreU3 (configContext (sf.withGhost g)))
        (Model.qs.eval (coreU2 (configContext (sf.withGhost g)))
          (Model.qs.eval (coreU1 (configContext (sf.withGhost g))) ψ)))) := rfl
  rw [e, h4]
  rfl

/-- The same on the reduced (scratch-erased) state space: the specification applied to a
scratch-free state with the ghost reinserted as zeros is the reduced action of the ghost
config's `approxGate`. -/
theorem approxSpec_reduced (g : sf.GhostScratch)
    (hcap : Hybrid.P₀Capacity (sf.ghostCtx g)) (iso : FullControlIsolated (sf.ghostCtx g))
    (ψ : ScratchFreeState g.scratch.ownedQubits)
    (hψ : insertZeroState g.scratch.ownedQubits ψ ∈ coreInputCode (sf.ghostCtx g)) :
    sf.approxSpec (insertZeroState g.scratch.ownedQubits ψ) =
      insertZeroState g.scratch.ownedQubits (eraseStateWires g.scratch.ownedQubits
        (Model.qs.eval (sf.withGhost g).approxGate (insertZeroState g.scratch.ownedQubits ψ))) := by
  rw [sf.approxSpec_eq_approxGate g hcap iso hψ]
  exact (insert_erase_state _ (oldCoreOutput_clean_scratch (sf.withGhost g) P₀Lowerer P₀_admissible iso
    (gateWorkspaceOK_P₀ (sf.withGhost g) hcap) hψ)).symm

/-- **Independence of the ghost.** Two ghost scratch registers give the same `approxGate` on
every state both declare clean. -/
theorem approxGate_ghost_independent (g₁ g₂ : sf.GhostScratch)
    (hcap₁ : Hybrid.P₀Capacity (sf.ghostCtx g₁)) (iso₁ : FullControlIsolated (sf.ghostCtx g₁))
    (hcap₂ : Hybrid.P₀Capacity (sf.ghostCtx g₂)) (iso₂ : FullControlIsolated (sf.ghostCtx g₂))
    {ψ : Model.State} (h₁ : ψ ∈ coreInputCode (sf.ghostCtx g₁))
    (h₂ : ψ ∈ coreInputCode (sf.ghostCtx g₂)) :
    Model.qs.eval (sf.withGhost g₁).approxGate ψ = Model.qs.eval (sf.withGhost g₂).approxGate ψ := by
  rw [← sf.approxSpec_eq_approxGate g₁ hcap₁ iso₁ h₁, sf.approxSpec_eq_approxGate g₂ hcap₂ iso₂ h₂]

theorem idealSpec_eq_idealGate (g : sf.GhostScratch) (ψ : Model.State) :
    sf.idealSpec ψ = Model.qs.eval (sf.withGhost g).idealGate ψ := rfl

/-! ## The specification commutes with `X q` off the named qubits -/

theorem step4Basis_flipBit {q : ℕ} (hn : q ∉ sf.named) (b : Model.ModelBasis) :
    sf.step4Basis (Frame.flipBit q b) = Frame.flipBit q (sf.step4Basis b) := by
  have hf : q ≠ sf.flag := fun h => hn (h ▸ sf.flag_mem_named)
  have hd : q ∉ (sf.data.grow 1).active.qubits := fun h => by
    have ho : q ∈ (sf.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact hn (sf.mem_named_data ho)
  have hw : q ∉ sf.work.active.qubits := fun h => hn (sf.mem_named_work (List.mem_append_left _ h))
  unfold step4Basis
  rw [Frame.bit_flipBit_ne (Ne.symm hf), Frame.toNat_flipBit hd, Frame.toNat_flipBit hw,
    Frame.writeNat_flipBit (Frame.not_mem_qubitReg.mpr hf)]

theorem step4Map_comm {q : ℕ} (hn : q ∉ sf.named) (ψ : Model.State) :
    sf.step4Map (Frame.Xq q ψ) = Frame.Xq q (sf.step4Map ψ) := by
  have e := Model.lift_ext (F := sf.step4Map ∘ₗ (Frame.Xq q).toLinearMap)
    (G := (Frame.Xq q).toLinearMap ∘ₗ sf.step4Map) fun b => by
      simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
      rw [Frame.Xq_ket, step4Map_ket, step4Map_ket, Frame.Xq_ket, sf.step4Basis_flipBit hn]
  exact LinearMap.congr_fun e ψ

theorem step3Map_comm {q : ℕ} (hn : q ∉ sf.named) : Frame.Comm sf.step3Map q := by
  have hf : q ≠ sf.flag := fun h => hn (h ▸ sf.flag_mem_named)
  have hd : q ∉ (sf.data.grow 1).active.qubits := fun h => by
    have ho : q ∈ (sf.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact hn (sf.mem_named_data ho)
  refine Frame.comm_trans (Frame.comm_perm fun b => ?_) (Frame.comm_perm fun b => ?_)
  · rw [Model.cmpGeConstPerm_apply, Model.cmpGeConstPerm_apply]
    exact Frame.cmpGeConstBasis_flipBit hd hf b
  · rw [Model.csubConstPerm_apply, Model.csubConstPerm_apply]
    exact Frame.csubConstBasis_flipBit hd hf b

/-- The finite set the ghost must avoid for the specification to commute with its flips. -/
def specFoot : Finset ℕ := Frame.gfoot sf.U1 ∪ Frame.gfoot sf.U2 ∪ Frame.gfoot sf.U5

theorem approxSpec_comm {q : ℕ} (hs : q ∉ sf.specFoot) (hn : q ∉ sf.named) (ψ : Model.State) :
    sf.approxSpec (Frame.Xq q ψ) = Frame.Xq q (sf.approxSpec ψ) := by
  simp only [specFoot, Finset.mem_union, not_or] at hs
  change Model.evalG sf.U5 (sf.step4Map (sf.step3Map (Model.evalG sf.U2 (Model.evalG sf.U1
    (Frame.Xq q ψ))))) = _
  rw [Frame.evalG_comm sf.U1 hs.1.1, Frame.evalG_comm sf.U2 hs.1.2, sf.step3Map_comm hn,
    sf.step4Map_comm hn, Frame.evalG_comm sf.U5 hs.2]
  rfl

theorem idealSpec_comm {q : ℕ} (hn : q ∉ sf.named) (ψ : Model.State) :
    sf.idealSpec (Frame.Xq q ψ) = Frame.Xq q (sf.idealSpec ψ) := by
  have hc : q ≠ sf.ctrl := fun h => hn (h ▸ sf.ctrl_mem_named)
  have hd : q ∉ sf.data.active.qubits := fun h =>
    hn (sf.mem_named_data (List.mem_append_left _ h))
  refine Frame.evalG_comm sf.idealGate ?_ ψ
  simp only [idealGate, Frame.gfoot, Finset.mem_insert, List.mem_toFinset, not_or]
  exact ⟨hc, hd⟩

theorem basisInput_flipBit {q : ℕ} (hn : q ∉ sf.named) {b : Model.ModelBasis}
    (hb : sf.BasisInput b) : sf.BasisInput (Frame.flipBit q b) := by
  have hd : q ∉ sf.data.active.qubits := fun h =>
    hn (sf.mem_named_data (List.mem_append_left _ h))
  refine ⟨?_, fun p hp => ?_⟩
  · have e : Model.mToNat sf.data.active (Frame.flipBit q b) = Model.mToNat sf.data.active b :=
      Frame.toNat_flipBit hd b
    rw [e]
    exact hb.1
  · have hpq : p ≠ q := fun h => hn (h ▸ sf.entryZero_named hp)
    rw [Frame.flipBit_apply_ne hpq]
    exact hb.2 p hp

/-! ## Lemma 7 without scratch: exactness -/

set_option maxRecDepth 8192 in
/-- **Exact equivalence of the scratch-free policy core (adapter lemmas 7 + 16).** For every
admissible policy `L`, with the pools placed by `Pools`, every policy site fitting them
(`SitesFit`) and the empty-band witness's leaf capacity on work and carry (`LeafCapacity`), the
policy core implements the scratch-free specification `approxSpec` on the scratch-free input code.
No scratch register occurs in the statement. -/
theorem core_eval (L : PhaseProductLowerer) (hP : L.policy.Admissible) (profile : sf.Profile)
    (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs) (sf.core L profile pl r) ψ = sf.approxSpec ψ := by
  let A := Frame.lfoot (sf.core L profile pl r) ∪ sf.specFoot
  let g := sf.ghostAbove A
  have hfr : ∀ q ∈ g.scratch.ownedQubits, q ∉ A ∧ q ∉ sf.named := fun _ h => sf.ghostAbove_fresh h
  refine Frame.eq_of_clean g.scratch.ownedQubits sf.BasisInput
    (Model.evalLG (sf.core L profile pl r)).toLinearMap sf.approxSpec
    (fun q hq b hb => sf.basisInput_flipBit (hfr q hq).2 hb)
    (fun q hq ψ => Frame.evalLG_comm _ (fun h => (hfr q hq).1 (Finset.mem_union_left _ h)) ψ)
    (fun q hq ψ => sf.approxSpec_comm (fun h => (hfr q hq).1 (Finset.mem_union_right _ h))
      (hfr q hq).2 ψ)
    (fun b hb hcl => ?_) ψ hψ
  have hk := coreInput_ket ((sf.coreBasisInput_iff g b).mpr ⟨hb, hcl⟩)
  have hiso := sf.ghostAbove_iso A
  have hcapg := sf.ghostAbove_P₀Capacity hcap A
  rw [sf.approxSpec_eq_approxGate g hcapg hiso hk]
  exact hybridCoreWith_eval L hP (sf.withGhost g) profile pl hpl hfit (r.toPolicy g) hiso hcapg hk

/-! ## The arithmetic error without scratch -/

set_option maxRecDepth 8192 in
theorem approxSpec_error_of {K : ℝ}
    (harith : ∀ η (cfg : ModMulConfig η) (ψ : Model.State), cfg.ValidState Model.qs ψ →
      ‖Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ‖ ≤ stepErr K η * ‖ψ‖)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    ‖sf.approxSpec ψ - sf.idealSpec ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  let A := sf.specFoot
  let g := sf.ghostAbove A
  let S := g.scratch.ownedQubits
  have hfr : ∀ q ∈ S, q ∉ A ∧ q ∉ sf.named := fun _ h => sf.ghostAbove_fresh h
  have hiso := sf.ghostAbove_iso A
  have hcapg := sf.ghostAbove_P₀Capacity hcap A
  have hD : ∀ q ∈ S, ∀ φ, (sf.approxSpec - sf.idealSpec) (Frame.Xq q φ) =
      Frame.Xq q ((sf.approxSpec - sf.idealSpec) φ) := by
    intro q hq φ
    rw [LinearMap.sub_apply, LinearMap.sub_apply, sf.approxSpec_comm (hfr q hq).1 (hfr q hq).2,
      sf.idealSpec_comm (hfr q hq).2, map_sub]
  have hclean : ∀ b, sf.BasisInput b → (∀ q ∈ S, b q = false) →
      (sf.approxSpec - sf.idealSpec) (Model.ket b) ∈ retainedCode (fun c => ∀ q ∈ S, c q = false) := by
    intro b hb hcl
    have hk := coreInput_ket ((sf.coreBasisInput_iff g b).mpr ⟨hb, hcl⟩)
    rw [LinearMap.sub_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [sf.approxSpec_eq_approxGate g hcapg hiso hk]
      exact oldCoreOutput_clean_scratch (sf.withGhost g) P₀Lowerer P₀_admissible hiso
        (gateWorkspaceOK_P₀ (sf.withGhost g) hcapg) hk
    · change Model.permLift (Model.idealCtrlModMulPerm sf.c sf.N sf.data.active sf.ctrl)
        (Model.ket b) ∈ _
      rw [Model.permLift_ket, Model.idealCtrlModMulPerm_apply]
      refine Frame.ket_mem_retainedCode fun q hq => ?_
      have hd : q ∉ sf.data.active.qubits := fun h =>
        (hfr q hq).2 (sf.mem_named_data (List.mem_append_left _ h))
      unfold Model.idealCtrlModMulBasis
      split
      · exact (Model.mBit_mWriteNat_not_mem hd).trans (hcl q hq)
      · exact hcl q hq
  have h := Frame.norm_le_of_clean S sf.BasisInput (sf.approxSpec - sf.idealSpec)
    (fun q hq b hb => sf.basisInput_flipBit (hfr q hq).2 hb) hD hclean (Real.sqrt_nonneg _)
    (fun φ hφ => by
      rw [← coreInputCode_eq] at hφ
      rw [LinearMap.sub_apply, sf.approxSpec_eq_approxGate g hcapg hiso hφ]
      exact harith η (sf.withGhost g) φ (coreInput_valid _ hφ)) ψ hψ
  rwa [LinearMap.sub_apply] at h

/-- **The scratch-free specification is within ForShor's `stepErr` of the ideal multiplier** on
the scratch-free input code (ForShor's `modMul_approx_valid_dist_uniform`, transported). -/
theorem approxSpec_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η), sf.LeafCapacity → ∀ ψ : Model.State,
        ψ ∈ sf.inputCode → ‖sf.approxSpec ψ - sf.idealSpec ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, harith⟩ := arithmetic_error_homogeneous
  exact ⟨K, hK, hmax, fun η sf hcap ψ hψ => sf.approxSpec_error_of harith hcap hψ⟩

/-! ## Lemma 8 without scratch: the approximate core -/

set_option maxRecDepth 8192 in
/-- **Error of the scratch-free approximate policy core (adapter lemmas 8 + 16).** Against the
ideal multiplier on the scratch-free input code, with the inherited `stepErr K η` and the four
leading-bit QFT allowances; no scratch register occurs in the statement. -/
theorem approxCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η) (profile : sf.Profile) (L : PhaseProductLowerer),
        L.policy.Admissible → ∀ (pl : PolicyPools), sf.Pools pl → sf.SitesFit L pl →
        ∀ (t1 t2 t5 : ℕ), sf.ApproxFit L pl t1 t2 t5 → ∀ (r : sf.Phases L pl),
        sf.LeafCapacity → ∀ (ψ : Model.State), ψ ∈ sf.inputCode →
        ‖evalLowCLM (sf.approxCore L profile pl r t1 t2 t5) ψ - sf.idealSpec ψ‖ ≤
          (stepErr K η + (ctBound (regSize sf.work.active) t1 : ℝ) +
           2 * (ctBound (regSize (sf.data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize sf.work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, harith⟩ := arithmetic_error_homogeneous
  refine ⟨K, hK, hmax, ?_⟩
  intro η sf profile L hP pl hpl hfit t1 t2 t5 hafit r hcap ψ hψ
  let g := sf.ghostAbove ∅
  have ha := approxHybridCoreWith_error_exact L hP (sf.withGhost g) profile pl hpl hfit hafit
    (r.toPolicy g) ψ (sf.inputCode_le_pools hpl hψ)
  have he : evalLowCLM (hybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g)) ψ =
      sf.approxSpec ψ := sf.core_eval L hP profile pl hpl hfit r hcap hψ
  rw [he] at ha
  have hb := sf.approxSpec_error_of harith hcap hψ
  change ‖evalLowCLM (approxHybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g) t1 t2 t5) ψ -
    sf.idealSpec ψ‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sf.approxSpec ψ) _).trans ?_
  push_cast at ha
  have ha' : ‖evalLowCLM (approxHybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g) t1 t2 t5) ψ -
      sf.approxSpec ψ‖ ≤ ((ctBound (regSize sf.work.active) t1 : ℝ) +
        2 * (ctBound (regSize (sf.data.grow 1).active) t2 : ℝ) +
        (ctBound (regSize sf.work.active) t5 : ℝ)) * ‖ψ‖ := ha
  linarith

/-! ## Lemma 12 without scratch: the peak -/

section Peak
open Shor.QubitCount
variable {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
  (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl)
include hP F hpl hfit

/-- **The peak of the scratch-free policy core (adapter lemmas 12 + 16)**, in ForShor's model,
an equality: from `base` (control, flag, data with carry bit, work, Step-4 helper) the peak with the
scratch charges of `L.policy.negation` is `|base|` plus the largest per-site term. -/
theorem core_peak :
    (sf.core L profile pl r).peakQubitsFor L.policy.negation sf.base =
      sf.base.card + (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0 := by
  have h := hybridCoreWith_peak hP F (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl hfit
    (r.toPolicy (sf.ghostAbove ∅))
  rw [← sf.core_eq (sf.ghostAbove ∅), ← sf.base_eq (sf.ghostAbove ∅)] at h
  exact h

theorem core_after : after (sf.core L profile pl r) true sf.base = sf.base := by
  have h := hybridCoreWith_after hP F (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl hfit
    (r.toPolicy (sf.ghostAbove ∅))
  rw [← sf.core_eq (sf.ghostAbove ∅), ← sf.base_eq (sf.ghostAbove ∅)] at h
  exact h

theorem core_wellFormed : WellFormed (sf.core L profile pl r) true sf.base := by
  have h := hybridCoreWith_wellFormed hP F (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl hfit
    (r.toPolicy (sf.ghostAbove ∅))
  rw [← sf.core_eq (sf.ghostAbove ∅), ← sf.base_eq (sf.ghostAbove ∅)] at h
  exact h

omit hP F hpl hfit in
/-- The base has `d + w + 4` qubits. -/
theorem base_card : sf.base.card = sf.data.width + sf.work.width + 4 :=
  hybridBase_card (sf.ghostAbove_iso ∅)

theorem core_peak_card :
    (sf.core L profile pl r).peakQubitsFor L.policy.negation sf.base =
      sf.data.width + sf.work.width + 4 +
        (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0 := by
  rw [sf.core_peak hP F profile pl hpl hfit r, sf.base_card]

end Peak

/-! ## The reduced form (lemma 9) without scratch -/

set_option maxRecDepth 8192 in
/-- The policy core on the reduced state space of any ghost (lemma 9's
`hybridCoreWith_reduced_intertwines`) implements the scratch-free specification. -/
theorem core_reduced (L : PhaseProductLowerer) (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile)
    (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl)
    (g : sf.GhostScratch) (hcap : Hybrid.P₀Capacity (sf.ghostCtx g))
    (iso : FullControlIsolated (sf.ghostCtx g)) (ψ : ScratchFreeState g.scratch.ownedQubits)
    (hψ : insertZeroState g.scratch.ownedQubits ψ ∈ coreInputCode (sf.ghostCtx g)) :
    insertZeroState g.scratch.ownedQubits
        (evalReducedCore g.scratch.ownedQubits (sf.core L profile pl r) ψ) =
      sf.approxSpec (insertZeroState g.scratch.ownedQubits ψ) := by
  rw [sf.approxSpec_eq_approxGate g hcap iso hψ]
  exact (hybridCoreWith_reduced_intertwines L hP F (sf.withGhost g) profile pl hpl hfit
    (r.toPolicy g) iso hcap ψ hψ).2

/-! ## Compatibility with `ModMulConfig` -/

/-- Forget the scratch register of a `ModMulConfig`. -/
def ofModMul (cfg : ModMulConfig η) : ScratchFreeConfig η where
  N := cfg.env.N
  data := cfg.env.data
  work := cfg.env.work
  c := cfg.c
  flag := cfg.flag
  ctrl := cfg.ctrl
  modulus_gt_one := cfg.env.modulus_gt_one
  data_capacity := cfg.env.data_capacity
  precision := cfg.env.precision
  circuit_workspace := cfg.env.circuit_workspace
  coprime := cfg.coprime
  layout := cfg.layout

/-- The scratch register of a `ModMulConfig`, as a ghost of its scratch-free part. -/
def scratchOf (cfg : ModMulConfig η) : (ofModMul cfg).GhostScratch :=
  ⟨cfg.env.scratch, cfg.step4_workspace⟩

theorem withGhost_ofModMul (cfg : ModMulConfig η) : (ofModMul cfg).withGhost (scratchOf cfg) = cfg :=
  rfl

section Compat
variable (cfg : ModMulConfig η) {L : PhaseProductLowerer} {pl : PolicyPools}

/-- The old roots, as roots of the scratch-free part. -/
def Phases.ofPolicy {cfg : ModMulConfig η} (r : PolicyPhases L (configContext cfg) pl) :
    (ofModMul cfg).Phases L pl :=
  ⟨r.load, r.subtract, r.unload⟩

theorem hybridCoreWith_eq (profile : FactoringProfile (configContext cfg))
    (r : PolicyPhases L (configContext cfg) pl) :
    hybridCoreWith L cfg profile pl r = (ofModMul cfg).core L profile pl (Phases.ofPolicy r) := rfl

theorem approxHybridCoreWith_eq (profile : FactoringProfile (configContext cfg))
    (r : PolicyPhases L (configContext cfg) pl) (t1 t2 t5 : ℕ) :
    approxHybridCoreWith L cfg profile pl r t1 t2 t5 =
      (ofModMul cfg).approxCore L profile pl (Phases.ofPolicy r) t1 t2 t5 := rfl

/-- Every premise on a `ModMulConfig` is the scratch-free premise of its scratch-free part. -/
theorem premises_iff :
    (FactoringProfile (configContext cfg) ↔ (ofModMul cfg).Profile) ∧
    (CorePools (configContext cfg) pl ↔ (ofModMul cfg).Pools pl) ∧
    (CoreSitesFit L (configContext cfg) pl ↔ (ofModMul cfg).SitesFit L pl) ∧
    (∀ t1 t2 t5, ApproxSitesFit L (configContext cfg) pl t1 t2 t5 ↔
      (ofModMul cfg).ApproxFit L pl t1 t2 t5) ∧
    hybridBase (configContext cfg) = (ofModMul cfg).base ∧
    Hybrid.valuation (configContext cfg) = (ofModMul cfg).valuation :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩

theorem leafCapacity_of (hcap : Hybrid.P₀Capacity (configContext cfg)) :
    (ofModMul cfg).LeafCapacity :=
  ⟨hcap.work, hcap.dataCarry⟩

theorem coreInputCode_le_ofModMul : coreInputCode (configContext cfg) ≤ (ofModMul cfg).inputCode :=
  (ofModMul cfg).coreInputCode_le (scratchOf cfg)

set_option maxRecDepth 8192 in
theorem approxGate_eq_approxSpec (hcap : Hybrid.P₀Capacity (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    Model.qs.eval cfg.approxGate ψ = (ofModMul cfg).approxSpec ψ :=
  ((ofModMul cfg).approxSpec_eq_approxGate (scratchOf cfg) hcap iso hψ).symm

theorem idealGate_eq_idealSpec (ψ : Model.State) :
    Model.qs.eval cfg.idealGate ψ = (ofModMul cfg).idealSpec ψ := rfl

end Compat

set_option maxRecDepth 8192 in
/-- **Compatibility (lemma 7).** ForShor-layout `hybridCoreWith_eval` is `core_eval` on the
scratch-free part, composed with the bridge at the config's own scratch register. -/
theorem hybridCoreWith_eval_of_scratchFree (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : Hybrid.P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  rw [approxGate_eq_approxSpec cfg hcap iso hψ]
  exact (ofModMul cfg).core_eval L hP profile pl hpl hfit (Phases.ofPolicy r)
    (leafCapacity_of cfg hcap) (coreInputCode_le_ofModMul cfg hψ)

set_option maxRecDepth 8192 in
/-- **Compatibility (lemma 8).** The ForShor-layout error statement of
`approxHybridCoreWith_error` follows from `approxCore_error` (it needs neither the scratch
isolation, the scratch capacity nor the validity premise). -/
theorem approxHybridCoreWith_error_of_scratchFree :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (L : PhaseProductLowerer), L.policy.Admissible → ∀ (pl : PolicyPools),
        CorePools (configContext cfg) pl → CoreSitesFit L (configContext cfg) pl →
        ∀ (t1 t2 t5 : ℕ), ApproxSitesFit L (configContext cfg) pl t1 t2 t5 →
        ∀ (r : PolicyPhases L (configContext cfg) pl),
        Hybrid.P₀Capacity (configContext cfg) →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) →
        ‖evalLowCLM (approxHybridCoreWith L cfg profile pl r t1 t2 t5) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
           2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := approxCore_error
  exact ⟨K, hK, hmax, fun η cfg profile L hP pl hpl hfit t1 t2 t5 hafit r hcap ψ hψ =>
    h η (ofModMul cfg) profile L hP pl hpl hfit t1 t2 t5 hafit (Phases.ofPolicy r)
      (leafCapacity_of cfg hcap) ψ (coreInputCode_le_ofModMul cfg hψ)⟩

/-- **Compatibility (lemma 12).** ForShor-layout `hybridCoreWith_peak` is `core_peak`. -/
theorem hybridCoreWith_peak_of_scratchFree {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (r : PolicyPhases L (configContext cfg) pl) :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (Hybrid.valuation (configContext cfg))).foldr max 0 :=
  (ofModMul cfg).core_peak hP F profile pl hpl hfit (Phases.ofPolicy r)

end ScratchFreeConfig

#print axioms ScratchFreeConfig.approxSpec_eq_approxGate
#print axioms ScratchFreeConfig.approxSpec_reduced
#print axioms ScratchFreeConfig.approxGate_ghost_independent
#print axioms ScratchFreeConfig.core_eval
#print axioms ScratchFreeConfig.approxSpec_error
#print axioms ScratchFreeConfig.approxCore_error
#print axioms ScratchFreeConfig.core_peak
#print axioms ScratchFreeConfig.core_peak_card
#print axioms ScratchFreeConfig.base_card
#print axioms ScratchFreeConfig.core_reduced
#print axioms ScratchFreeConfig.hybridCoreWith_eval_of_scratchFree
#print axioms ScratchFreeConfig.approxHybridCoreWith_error_of_scratchFree
#print axioms ScratchFreeConfig.hybridCoreWith_peak_of_scratchFree
#print axioms ScratchFreeConfig.premises_iff

end Hybrid
