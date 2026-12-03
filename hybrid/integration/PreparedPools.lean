import PolicyCore
import Hybrid.PolicyAuthority
import Hybrid.TwoSlot

/-!
# Lemma 13 / seam σ2: the comparator's authority with a clean pool grant

Side condition **S2 (frame)**: the pools are owned by nobody else at the comparator: disjoint from the
operands (`flag`, `top`, `work`, `data`), from the helper and from the global control, so they can be
granted `.clean` beside `PreparedComparator.root`'s roles (`PoolsApart`). `CorePools`, already a
premise of every policy core theorem, implies it on the core layout (`poolsApart_of_corePools`).

The root supply `supplyWithPools` offers the helper and the pools as caller-clean, delegable
workspace (`admissionWithPools`). Inside the invocation the helper is promoted to data and the pools
are not (`scopeWithPools`, a `RootPreparedScope` with `prepared := [helper]`), exactly as
`PreparedComparator.scope` does for `chosen_authorized`. Under that authority the comparator whose
every product and CT site is the policy middle is authorized (`chosen_authorized_policy`).

No circuit is changed; there is no emission or price effect.
-/

namespace Hybrid

open Shor ArithmeticAQFT PhaseProduct.Physical

namespace PreparedComparator

/-- The qubits of both pools. -/
def poolQubits (pl : PolicyPools) : List Nat := pl.X.qubits ++ pl.Z.qubits

/-- The helper and the pools: the caller-clean, delegable offer. -/
def poolOffer (l : Layout) (pl : PolicyPools) : Set Nat := {q | q = l.helper ∨ q ∈ poolQubits pl}

/-- `supply` with the pools offered caller-clean and delegable beside the helper. -/
def supplyWithPools (l : Layout) (globalCtrl : Nat) (pl : PolicyPools) : RootSupply Nat where
  data := {q | q ∈ operands l}
  controls := {globalCtrl}
  grant := {clean := poolOffer l pl, delegate := poolOffer l pl}

/-- `root` with the pools granted clean (and delegable). -/
def rootWithPools (l : Layout) (globalCtrl : Nat) (pl : PolicyPools) : Authority Nat where
  role q := if q = globalCtrl then .control else if q = l.helper then .clean
    else if q ∈ poolQubits pl then .clean
    else if q ∈ operands l then .data else .frame
  origin q := if q = globalCtrl then .rootControl else if q = l.helper then .callerClean
    else if q ∈ poolQubits pl then .callerClean
    else if q ∈ operands l then .rootData else .protected
  locked := {globalCtrl}
  delegate := poolOffer l pl

/-- The pools avoid every role-carrying wire of the comparator. -/
def PoolsApart (l : Layout) (globalCtrl : Nat) (pl : PolicyPools) : Prop :=
  ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ≠ globalCtrl ∧ q ≠ l.helper ∧ q ∉ operands l

/-- **σ2.** `CorePools` gives `PoolsApart` on the core's layout. -/
theorem poolsApart_of_corePools {ctx : ArithmeticContext} {pl : PolicyPools}
    (hpl : CorePools ctx pl) : PoolsApart (coreLayout ctx) ctx.ctrl pl := by
  intro q hq
  obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := hpl.2.2 q hq
  refine ⟨h5, h2, ?_⟩
  change q ∉ ctx.flag :: dataTop ctx :: ((coreLayout ctx).work.qubits ++ ctx.data.active.qubits)
  rw [coreLayout_work]
  simp [h1, h4, h6, h7]

variable {l : Layout} {ctrl : Nat} {pl : PolicyPools}

private theorem helper_outside' (l : Layout) : l.helper ∉ operands l := by
  simp [operands,l.flag_ne_helper.symm,l.top_ne_helper.symm,l.helper_not_low,
    l.helper_not_high,l.helper_not_data]

private theorem ctrl_operands (a : PreparedComparator l ctrl) : ctrl ∉ operands l := a.ctrl_outside

private theorem ctrl_pools (hp : PoolsApart l ctrl pl) : ctrl ∉ poolQubits pl :=
  fun h => (hp ctrl h).1 rfl

private theorem helper_pools (hp : PoolsApart l ctrl pl) : l.helper ∉ poolQubits pl :=
  fun h => (hp l.helper h).2.1 rfl

private theorem pool_operands (hp : PoolsApart l ctrl pl) {q : Nat} (hq : q ∈ poolQubits pl) :
    q ∉ operands l := (hp q hq).2.2

private theorem operand_ne_ctrl (a : PreparedComparator l ctrl) {q : Nat} (hq : q ∈ operands l) :
    q ≠ ctrl := by
  rintro rfl
  exact a.ctrl_outside hq

private theorem operand_ne_helper {q : Nat} (hq : q ∈ operands l) : q ≠ l.helper := by
  rintro rfl
  exact helper_outside' l hq

theorem admissionWithPools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    RootAdmission (supplyWithPools l ctrl pl) (rootWithPools l ctrl pl) := by
  have hco := ctrl_operands a
  have hcp := ctrl_pools hp
  have hhp := helper_pools hp
  have hho := helper_outside' l
  have hch := a.ctrl_ne_helper
  constructor
  · refine ⟨fun _ _ h => h, ?_⟩
    intro q hq
    exact Or.inl hq
  · constructor
    · intro q hq hc
      exact operand_ne_ctrl a hq hc
    · intro q hq hg
      rcases hq with hq | hq
      · have hq' : q ∈ operands l := hq
        rcases hg with hg | hg
        · rcases hg with hg | hg
          · exact operand_ne_helper hq' hg
          · exact pool_operands hp hg hq'
        · exact hg
      · have he : q = ctrl := hq
        subst he
        rcases hg with hg | hg
        · rcases hg with hg | hg
          · exact hch hg
          · exact hcp hg
        · exact hg
  · intro q
    change _ ↔ q ∈ operands l
    by_cases hc : q = ctrl
    · subst hc; simp [rootWithPools, hco]
    by_cases hh : q = l.helper
    · subst hh; simp [rootWithPools, hc, hho]
    by_cases hq : q ∈ poolQubits pl
    · simp [rootWithPools, hc, hh, hq, pool_operands hp hq]
    · by_cases hd : q ∈ operands l <;> simp [rootWithPools, hc, hh, hq, hd]
  · intro q
    change _ ↔ q = ctrl
    by_cases hc : q = ctrl
    · subst hc; simp [rootWithPools]
    by_cases hh : q = l.helper
    · simp [rootWithPools, hh]
    by_cases hq : q ∈ poolQubits pl
    · simp [rootWithPools, hc, hh, hq]
    · by_cases hd : q ∈ operands l <;> simp [rootWithPools, hc, hh, hq, hd]
  · intro q h
    change q = l.helper ∨ q ∈ poolQubits pl
    by_cases hc : q = ctrl
    · subst hc; simp [rootWithPools] at h
    by_cases hh : q = l.helper
    · exact Or.inl hh
    by_cases hq : q ∈ poolQubits pl
    · exact Or.inr hq
    · by_cases hd : q ∈ operands l <;> simp [rootWithPools, hc, hh, hq, hd] at h
  · intro q h
    exfalso
    by_cases hc : q = ctrl
    · subst hc; simp [rootWithPools] at h
    by_cases hh : q = l.helper
    · simp [rootWithPools, hh, hch.symm] at h
    by_cases hq : q ∈ poolQubits pl
    · simp [rootWithPools, hc, hh, hq] at h
    · by_cases hd : q ∈ operands l <;> simp [rootWithPools, hc, hh, hq, hd] at h
  · intro q
    by_cases hc : q = ctrl
    · subst hc
      simp [rootWithPools, supplyWithPools, poolOffer, RootSupply.OriginAt]
    by_cases hh : q = l.helper
    · subst hh
      simp [rootWithPools, supplyWithPools, poolOffer, RootSupply.OriginAt, hc]
    by_cases hq : q ∈ poolQubits pl
    · simp [rootWithPools, supplyWithPools, poolOffer, RootSupply.OriginAt, hc, hh, hq]
    · by_cases hd : q ∈ operands l <;>
        simp [rootWithPools, supplyWithPools, poolOffer, RootSupply.OriginAt, hc, hh, hq, hd]
  · intro q
    rfl
  · exact fun _ hq => hq

/-- The invocation scope: the helper promoted to data, the pools still clean. -/
def scopeWithPools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    RootPreparedScope (rootWithPools l ctrl pl) where
  supply := supplyWithPools l ctrl pl
  admission := admissionWithPools a hp
  prepared := [l.helper]
  clean := by
    intro q hq
    have he := List.mem_singleton.mp hq
    subst q
    simp [rootWithPools, a.ctrl_ne_helper.symm]
  originClean := by
    intro q hq
    have he := List.mem_singleton.mp hq
    subst q
    simp [rootWithPools, a.ctrl_ne_helper.symm]
  delegated := by
    intro q hq
    have he := List.mem_singleton.mp hq
    subst q
    exact show l.helper = l.helper ∨ l.helper ∈ poolQubits pl from Or.inl rfl

theorem pools_provenance (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) {q : Nat}
    (hq : q ∈ pl.X.qubits ++ pl.Z.qubits) :
    q ∈ (a.scopeWithPools hp).supply.grant.clean ∧ q ∈ (a.scopeWithPools hp).supply.grant.delegate ∧
      (a.scopeWithPools hp).authority.origin q = .callerClean := by
  have hq' : q ∈ poolQubits pl := hq
  obtain ⟨hc, hh, _⟩ := hp q hq
  have ho : q ∈ poolOffer l pl := show q = l.helper ∨ q ∈ poolQubits pl from Or.inr hq'
  exact ⟨ho, ho, by
    simp [scopeWithPools, RootPreparedScope.authority, rootWithPools, hc, hh, hq']⟩

theorem helper_provenance_pools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    l.helper ∈ (a.scopeWithPools hp).supply.grant.clean ∧
      l.helper ∈ (a.scopeWithPools hp).supply.grant.delegate ∧
      (a.scopeWithPools hp).authority.origin l.helper = .callerClean :=
  (a.scopeWithPools hp).provenance (by simp [scopeWithPools])

private theorem root_role_ne_control {q : Nat} (hc : q ≠ ctrl) :
    (rootWithPools l ctrl pl).role q ≠ .control := by
  simp only [rootWithPools, ite_eq_right hc]
  split_ifs <;> decide

private theorem root_origin_ne_control {q : Nat} (hc : q ≠ ctrl) :
    (rootWithPools l ctrl pl).origin q ≠ .rootControl := by
  simp only [rootWithPools, ite_eq_right hc]
  split_ifs <;> decide

theorem scope_unlocked (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) {q : Nat}
    (hc : q ≠ ctrl) : q ∉ (a.scopeWithPools hp).authority.controls := by
  rintro ((hl | hr | ho) | hr | ho)
  · exact hc hl
  · exact root_role_ne_control hc hr
  · exact root_origin_ne_control hc ho
  · change (if q ∈ [l.helper] then Role.data else (rootWithPools l ctrl pl).role q) = .control at hr
    split_ifs at hr
    exact root_role_ne_control hc hr
  · exact root_origin_ne_control hc ho

theorem pools_granted (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    PoolsGranted (a.scopeWithPools hp).authority pl := by
  intro q hq
  have hq' : q ∈ poolQubits pl := hq
  obtain ⟨hc, hh, _⟩ := hp q hq
  simp [scopeWithPools, RootPreparedScope.authority, rootWithPools, hc, hh, hq']

theorem mutable_role_pools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) {q : Nat}
    (h : q ∈ mutable l) : (a.scopeWithPools hp).authority.role q = .data := by
  by_cases hh : q = l.helper
  · subst hh
    simp [scopeWithPools, RootPreparedScope.authority]
  · have hd : q ∈ operands l := (mutable_cases h).resolve_left hh
    have hc : q ≠ ctrl := operand_ne_ctrl a hd
    have hq : q ∉ poolQubits pl := fun hq => pool_operands hp hq hd
    simp [scopeWithPools, RootPreparedScope.authority, rootWithPools, hh, hc, hq, hd]

theorem mutable_data_pools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    ∀ q ∈ mutable l, (a.scopeWithPools hp).authority.role q = .data ∧
      q ∉ (a.scopeWithPools hp).authority.controls :=
  fun _ h => ⟨a.mutable_role_pools hp h, a.scope_unlocked hp (a.mutable_ctrl h)⟩

private theorem permitted_address_pools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl)
    {q : Nat} (h : q ∈ mutable l) : q ∈ (a.scopeWithPools hp).authority.access := by
  change (a.scopeWithPools hp).authority.role q ≠ .frame
  rw [a.mutable_role_pools hp h]
  decide

theorem mutable_access_pools (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    ∀ q ∈ mutable l, q ∈ (a.scopeWithPools hp).authority.access ∧
      q ∉ (a.scopeWithPools hp).authority.controls :=
  fun _ h => ⟨a.permitted_address_pools hp h, a.scope_unlocked hp (a.mutable_ctrl h)⟩

private theorem maskedCopy_authorizedP (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl) :
    QuantumAuthorizedP (a.scopeWithPools hp).authority (maskedCopy l) := by
  have ht : l.top ∈ mutable l := by simp [mutable]
  have hf : l.flag ∈ mutable l := by simp [mutable]
  have hh : l.helper ∈ mutable l := by simp [mutable]
  have hX : Permitted (a.scopeWithPools hp).authority (.x l.top) := by
    refine ⟨trivial,?_,?_⟩
    · simpa [PhaseProduct.Physical.Gate.address] using a.permitted_address_pools hp ht
    · simpa [PhaseProduct.Physical.Gate.writes] using a.scope_unlocked hp (a.mutable_ctrl ht)
  have hT : Permitted (a.scopeWithPools hp).authority (.ccx l.top l.helper l.flag) := by
    refine ⟨?_,?_,?_⟩
    · simp [PhaseProduct.Physical.Gate.Valid,l.top_ne_helper,l.flag_ne_top.symm,l.flag_ne_helper.symm]
    · simp [PhaseProduct.Physical.Gate.address,Set.insert_subset_iff,
        a.permitted_address_pools hp ht,a.permitted_address_pools hp hh,a.permitted_address_pools hp hf]
    · simpa [PhaseProduct.Physical.Gate.writes] using a.scope_unlocked hp (a.mutable_ctrl hf)
  exact .base (.seq (.physical _ hX) (.seq (.physical _ hT) (.physical _ hX)))

/-- `chosen_authorized` over `QuantumAuthorizedP`, under the pool-granting scope. -/
theorem chosen_authorizedP (a : PreparedComparator l ctrl) (hp : PoolsApart l ctrl pl)
    (p : TransferChoices) (M : Nat)
    (hpa : p.AuthorizedP (a.scopeWithPools hp).authority (mutable l)) :
    QuantumAuthorizedP (a.scopeWithPools hp).authority (chosenComparator p l M) := by
  have hL : l.lowWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hH : l.highWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hA : l.accum.qubits ⊆ mutable l := by
    intro q hq
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  have hc := p.circuit_authorizedP hpa (a.mutable_access_pools hp) (-(M:Int))
    l.lowWork l.highWork l.accum hL hH hA l.low_accum l.high_accum
  have hm := a.maskedCopy_authorizedP hp
  exact .seq hm (.seq hc (.seq hm (.adj hc)))

/-- **Lemma 13 target.** The comparator whose every product and CT site is the policy middle on
the fixed pools is authorized under the comparator's scope with the pools granted clean. -/
theorem chosen_authorized_policy (a : PreparedComparator l ctrl)
    (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) (hp : PoolsApart l ctrl pl) (M : Nat) :
    QuantumAuthorizedP (a.scopeWithPools hp).authority
      (streamedComparator (policyMiddle L pl) l M) := by
  rw [streamedComparator_eq_chosen]
  exact a.chosen_authorizedP hp _ M (TransferChoices.uniform_authorizedP
    (policyMiddle_authorizedP L F pl (a.pools_granted hp) (a.mutable_data_pools hp)))

/-- The two-slot comparator (`streamedComparatorG`, the provider cores' Step 4) with the policy
middle at every product site, for any three accumulator/low-word transforms that are themselves
authorized under the same scope. -/
theorem chosenG_authorized_policy (a : PreparedComparator l ctrl)
    (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) (hp : PoolsApart l ctrl pl) (M : Nat)
    {Fz Fa F1 : LowGate}
    (hz : QuantumAuthorizedP (a.scopeWithPools hp).authority Fz)
    (ha : QuantumAuthorizedP (a.scopeWithPools hp).authority Fa)
    (h1 : QuantumAuthorizedP (a.scopeWithPools hp).authority F1) :
    QuantumAuthorizedP (a.scopeWithPools hp).authority
      (streamedComparatorG (policyMiddle L pl) l M Fz Fa F1) := by
  have hL : l.lowWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hH : l.highWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hA : l.accum.qubits ⊆ mutable l := by
    intro q hq
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  have hpm := policyMiddle_authorizedP L F pl (a.pools_granted hp) (a.mutable_data_pools hp)
  have hm := a.maskedCopy_authorizedP hp
  have hx := hpm l.lowWork l.accum (2 * (-(M:ℤ) : ℚ) / (ASize l.lowWork * ASize l.accum))
    l.low_accum hL hA
  have hy := hpm l.lowWork l.accum (-2 / (ASize l.lowWork * ASize l.accum)) l.low_accum hL hA
  have hw := hpm l.highWork l.accum (2 * (-(M:ℤ) : ℚ) / ASize l.accum) l.high_accum hH hA
  have hb : QuantumAuthorizedP (a.scopeWithPools hp).authority
      (streamBodyG (policyMiddle L pl) l M Fz Fa F1) := by
    unfold streamBodyG splitTransferWithHighG splitTransferG splitTransferRegionG fourierMulG
      splitActions
    split
    · exact .seq hz (.seq hx (.seq (.seq ha (.adj h1)) (.seq hy (.adj hz))))
    · exact .seq hz (.seq (.seq hw hx) (.seq (.seq ha (.adj h1)) (.seq hy (.adj hz))))
  unfold streamedComparatorG computeCopyUncompute
  exact .seq hm (.seq hb (.seq hm (.adj hb)))

end PreparedComparator

/-- **σ2 on the core.** Under `FullControlIsolated` and `CorePools` (the premises of every policy
core theorem), the core's Step 4 policy comparator is authorized with the pools granted clean. -/
theorem core_chosen_authorized_policy (ctx : ArithmeticContext) (iso : FullControlIsolated ctx)
    (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {pl : PolicyPools} (hpl : CorePools ctx pl) :
    QuantumAuthorizedP
      ((core_preparedComparator ctx iso).scopeWithPools
        (PreparedComparator.poolsApart_of_corePools hpl)).authority
      (streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx)) :=
  (core_preparedComparator ctx iso).chosen_authorized_policy L F pl _ (oddPart ctx)

#print axioms PreparedComparator.poolsApart_of_corePools
#print axioms PreparedComparator.admissionWithPools
#print axioms PreparedComparator.pools_provenance
#print axioms PreparedComparator.helper_provenance_pools
#print axioms PreparedComparator.scope_unlocked
#print axioms PreparedComparator.pools_granted
#print axioms PreparedComparator.mutable_data_pools
#print axioms PreparedComparator.chosen_authorizedP
#print axioms PreparedComparator.chosen_authorized_policy
#print axioms PreparedComparator.chosenG_authorized_policy
#print axioms core_chosen_authorized_policy

end Hybrid
