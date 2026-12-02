import Hybrid.PhaseProvider

namespace Hybrid
open PhaseProduct.Physical
open PhaseProduct.Physical.Cuccaro PhaseProduct.Physical.KMY

/-- A supplied internal KMY layout. The left low/high pair at its last
position is split out: the low bit is the explicit dirty input loan and
the high bit is excluded from the dirty sum. -/
structure KMYPlan (site : PhaseSite) where
  eligible : site.Apart
  leftShort : Cells Nat
  rightFull : Cells Nat
  borrowed : Nat
  excluded : Nat
  legal : ReuseLegal site.control borrowed excluded leftShort rightFull
  equalHalves : (leftShort ++ [(borrowed,excluded)]).length = rightFull.length
  nontrivial : 0 < leftShort.length
  left_eq : site.left =
    src (leftShort ++ [(borrowed,excluded)]) ++ dst (leftShort ++ [(borrowed,excluded)])
  right_eq : site.right = src rightFull ++ dst rightFull

namespace KMYPlan
variable {site : PhaseSite}

def leftFull (p : KMYPlan site) : Cells Nat := p.leftShort ++ [(p.borrowed,p.excluded)]

private theorem addr_iff (p : Cells Nat) (q : Nat) : q ∈ addr p ↔ q ∈ src p ++ dst p := by
  constructor
  · rintro ⟨a,b,hab,hq⟩
    rcases hq with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem hab)
    · exact List.mem_append_right _ (List.mem_map_of_mem hab)
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp h
      exact ⟨a,b,hab,Or.inl rfl⟩
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp h
      exact ⟨a,b,hab,Or.inr rfl⟩

theorem left_addr (p : KMYPlan site) (q : Nat) : q ∈ addr p.leftFull ↔ q ∈ site.left := by
  rw [p.left_eq]
  exact addr_iff _ _

theorem right_addr (p : KMYPlan site) (q : Nat) : q ∈ addr p.rightFull ↔ q ∈ site.right := by
  rw [p.right_eq]
  exact addr_iff _ _

private theorem left_short (p : KMYPlan site) {q : Nat} (h : q ∈ addr p.leftShort) :
    q ∈ site.left :=
  (p.left_addr q).mp (addr_snoc.mpr (Or.inl h))

theorem borrowed_mem (p : KMYPlan site) : p.borrowed ∈ site.left :=
  (p.left_addr _).mp (addr_snoc.mpr (Or.inr (Or.inl rfl)))

theorem excluded_mem (p : KMYPlan site) : p.excluded ∈ site.left :=
  (p.left_addr _).mp (addr_snoc.mpr (Or.inr (Or.inr rfl)))

private theorem datum (p : KMYPlan site) (q : Nat) (h : q ∈ site.left ++ site.right) :
    site.rootAuthority.role q = .data :=
  (site.root_data p.eligible q).mpr h

private theorem input_notControl (p : KMYPlan site) {q : Nat}
    (h : q ∈ site.left ++ site.right) : q ∉ site.rootAuthority.controls :=
  fun hc => site.controls_apart p.eligible ((site.root_control q).mp hc) h

private theorem borrowed_data (p : KMYPlan site) :
    site.rootAuthority.role p.borrowed = .data :=
  p.datum _ (List.mem_append_left _ p.borrowed_mem)

private theorem excluded_data (p : KMYPlan site) :
    site.rootAuthority.role p.excluded = .data :=
  p.datum _ (List.mem_append_left _ p.excluded_mem)

def grant (p : KMYPlan site) : Grant Nat := {dirty := {p.borrowed}}

def sumLayout (p : KMYPlan site) : Layout Nat := fun q =>
  if q = p.borrowed then .dirty
  else if q = p.excluded then .frame
  else site.rootAuthority.role q

abbrev sumAuthority (p : KMYPlan site) : Authority Nat :=
  childAuthority site.rootAuthority p.grant p.sumLayout

theorem sum_noClean (p : KMYPlan site) (q : Nat) : p.sumLayout q ≠ .clean := by
  by_cases hb : q = p.borrowed <;> by_cases he : q = p.excluded <;>
    simp [sumLayout,hb,he,p.legal.highDirty,site.root_noClean]

private theorem borrowed_lend (p : KMYPlan site) : p.borrowed ∈ site.rootAuthority.mayLend := by
  have h := p.borrowed_data
  change site.rootAuthority.role p.borrowed ≠ .frame ∧
    p.borrowed ∉ site.rootAuthority.controls ∧
    (p.borrowed ∈ site.rootAuthority.workspace → p.borrowed ∈ site.rootAuthority.delegate)
  refine ⟨by simp [h], p.input_notControl (List.mem_append_left _ p.borrowed_mem), ?_⟩
  simp [Authority.workspace,h]

theorem binding (p : KMYPlan site) : Binding site.rootAuthority p.grant p.sumLayout := by
  constructor
  · simp [Grant.WellFormed,grant]
  · intro q h
    have he : q = p.borrowed := by simpa [grant] using h
    exact he ▸ p.borrowed_lend
  · intro q h
    by_cases hb : q = p.borrowed
    · exact fun hq => by rw [hb,p.borrowed_data] at hq; contradiction
    · by_cases he : q = p.excluded
      · exact (h (by simp [sumLayout,he,p.legal.highDirty])).elim
      · change site.rootAuthority.role q ≠ .frame
        simpa [sumLayout,hb,he] using h
  · intro q h
    have hb : q = p.borrowed := by
      by_contra hb
      by_cases he : q = p.excluded
      · simp [sumLayout,he,p.legal.highDirty] at h
      · exact (site.root_noDirty q (by simpa [sumLayout,hb,he] using h))
    subst q
    exact ⟨by simp [grant],p.borrowed_lend⟩
  · exact fun q h => (p.sum_noClean q h).elim
  · intro q hc _
    have hb : q ≠ p.borrowed := by
      rintro rfl
      exact p.input_notControl (List.mem_append_left _ p.borrowed_mem) hc
    have he : q ≠ p.excluded := by
      rintro rfl
      exact p.input_notControl (List.mem_append_left _ p.excluded_mem) hc
    simp [sumLayout,hb,he,(site.root_control_role q).mpr ((site.root_control q).mp hc)]
  · intro q hw
    exact hw.elim (fun h => (site.root_noClean q h).elim) (fun h => (site.root_noDirty q h).elim)

theorem offer (p : KMYPlan site) : StrictOffer site.rootAuthority p.grant p.sumLayout := by
  constructor
  · simp [grant]
  · intro q hq
    have h : q = p.borrowed := by simpa [grant] using hq
    simp [sumLayout,h]

def sumProgram (p : KMYPlan site) : Circuit Nat :=
  dirty site.control p.borrowed p.leftShort p.rightFull (radix p.leftFull * site.coefficient)

def sumEffect (p : KMYPlan site) (s : Logical p.sumLayout) : ℚ :=
  sumPhase site.control p.leftShort p.rightFull (radix p.leftFull * site.coefficient)
    (logicalBits p.sumLayout s)

private theorem shortened_root_data (p : KMYPlan site) {q : Nat}
    (hl : q ∈ addr p.leftShort) : site.rootAuthority.role q = .data :=
  p.datum q (List.mem_append_left _ (p.left_short hl))

private theorem right_root_data (p : KMYPlan site) {q : Nat}
    (hr : q ∈ addr p.rightFull) : site.rootAuthority.role q = .data :=
  p.datum q (List.mem_append_right _ ((p.right_addr q).mp hr))

private theorem short_data (p : KMYPlan site) {q : Nat} (hq : q ∈ addr p.leftShort) :
    p.sumLayout q = .data := by
  have hb : q ≠ p.borrowed := fun h => p.legal.toLegal.xDirty (h ▸ hq)
  have he : q ≠ p.excluded := fun h => p.legal.highFresh (h ▸ hq)
  simp [sumLayout,hb,he,p.shortened_root_data hq]

private theorem right_data (p : KMYPlan site) {q : Nat} (hq : q ∈ addr p.rightFull) :
    p.sumLayout q = .data := by
  have hb : q ≠ p.borrowed := fun h => p.legal.toLegal.zDirty (h ▸ hq)
  have he : q ≠ p.excluded := fun h => p.legal.highZ (h ▸ hq)
  simp [sumLayout,hb,he,p.right_root_data hq]

private theorem sum_control (p : KMYPlan site) {q : Nat} (hq : q ∈ site.control) :
    p.sumLayout q = .control := by
  simp [sumLayout,p.legal.toLegal.controlDirty q hq,p.legal.controlHigh q hq,
    (site.root_control_role q).mpr hq]

theorem sum_exact (p : KMYPlan site) : Exact p.sumProgram p.sumLayout p.sumEffect := by
  intro s _
  rw [sumProgram,run_dirty p.legal.toLegal]
  let read := logicalBits p.sumLayout (toLogical p.sumLayout s)
  have hctrl : enableBit site.control read = enableBit site.control s := by
    cases h : site.control with
    | none => rfl
    | some q =>
      simp only [enableBit, Option.elim_some]
      exact congrArg bitVal (logicalBits_at _ _ (Or.inr (p.sum_control (by simp [h]))))
  have hl : total p.leftShort read = total p.leftShort s := by
    unfold total
    rw [value_agree _ _ _ (fun q h => logicalBits_at _ _ (Or.inl (p.short_data (src_addr _ h)))),
        value_agree _ _ _ (fun q h => logicalBits_at _ _ (Or.inl (p.short_data (dst_addr _ h))))]
  have hr : total p.rightFull read = total p.rightFull s := by
    unfold total
    rw [value_agree _ _ _ (fun q h => logicalBits_at _ _ (Or.inl (p.right_data (src_addr _ h)))),
        value_agree _ _ _ (fun q h => logicalBits_at _ _ (Or.inl (p.right_data (dst_addr _ h))))]
  change (s,(radix p.leftFull * site.coefficient)*enableBit site.control s*
    total p.leftShort s*total p.rightFull s) =
    (s,(radix p.leftFull * site.coefficient)*enableBit site.control read*
    total p.leftShort read*total p.rightFull read)
  rw [hctrl,hl,hr]

private theorem sum_controls_sub (p : KMYPlan site) {q : Nat}
    (hq : q ∈ p.sumAuthority.controls) : q ∈ site.rootAuthority.controls := by
  rcases hq with h | h | h
  · exact h
  · change p.sumLayout q = .control at h
    have hb : q ≠ p.borrowed := fun hq => by simp [sumLayout,hq] at h
    have he : q ≠ p.excluded := fun hq => by
      have hne : p.excluded ≠ p.borrowed := p.legal.highDirty
      simp [sumLayout,hq,hne] at h
    have hc : site.rootAuthority.role q = .control := by simpa [sumLayout,hb,he] using h
    exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr h)

private theorem sum_authorized (p : KMYPlan site) :
    (Trace.gates p.sumProgram).Authorized p.sumAuthority := by
  change ∀ g ∈ p.sumProgram, Permitted p.sumAuthority g
  apply permitted_of_bounds (e := p.sumAuthority) (W := {q | q ∉ site.rootAuthority.controls})
  · apply safe_dirty p.legal.toLegal
    · intro q hq
      change p.sumLayout q ≠ .frame
      simp [p.sum_control hq]
    · change p.sumLayout p.borrowed ≠ .frame
      simp [sumLayout]
    · intro q hq
      change p.sumLayout q ≠ .frame
      simp [p.short_data hq]
    · intro q hq
      change p.sumLayout q ≠ .frame
      simp [p.right_data hq]
  · apply writes_dirty
    · exact p.input_notControl (List.mem_append_left _ p.borrowed_mem)
    · exact fun q hq => p.input_notControl (List.mem_append_left _ (p.left_short hq))
    · exact fun q hq => p.input_notControl (List.mem_append_right _ ((p.right_addr q).mp hq))
  · exact fun q hq hc => hq (p.sum_controls_sub hc)

def trace (p : KMYPlan site) : Trace Nat :=
  .seq (.gates (product site.control (src p.leftFull) (src p.rightFull)
    ((1-radix p.leftFull)*site.coefficient)))
    (.seq (.gates (product site.control (dst p.leftFull) (dst p.rightFull)
      ((radix p.leftFull^2-radix p.leftFull)*site.coefficient)))
      (.seq (.gates (against site.control p.borrowed p.rightFull
        (radix p.leftFull*site.coefficient*radix p.leftShort)))
        (.seq (.gates (against site.control p.excluded p.rightFull
          (radix p.leftFull*site.coefficient*radix p.leftShort)))
          (.call (site.id ++ "/internal-kmy-sum") p.grant p.sumLayout p.sumEffect
            (.gates p.sumProgram)))))

theorem program_eq (p : KMYPlan site) :
    p.trace.program = internalNode site.control p.borrowed p.excluded p.leftShort p.rightFull site.coefficient := by
  rfl

private theorem parent_access (p : KMYPlan site) {q : Nat}
    (h : q ∈ site.left ++ site.right) : q ∈ site.rootAuthority.access := by
  simp [Authority.access,p.datum q h]

private theorem ctrl_access {site : PhaseSite} (q : Nat) (h : q ∈ site.control) :
    q ∈ site.rootAuthority.access := by
  simp [Authority.access,(site.root_control_role q).mpr h]

private theorem leaf_product (p : KMYPlan site) {xs zs : List Nat} {c : ℚ}
    (h : KMY.Apart site.control xs zs) (hx : xs ⊆ site.left) (hz : zs ⊆ site.right) :
    (Trace.gates (product site.control xs zs c)).Authorized site.rootAuthority := by
  change ∀ g ∈ product site.control xs zs c, Permitted site.rootAuthority g
  apply permitted_of_bounds (e := site.rootAuthority) (W := {q | q ∉ site.rootAuthority.controls})
  · exact safe_product h ctrl_access
      (fun _ h => p.parent_access (List.mem_append_left _ (hx h)))
      (fun _ h => p.parent_access (List.mem_append_right _ (hz h))) c
  · exact writes_product _ _ _ _ _
      (fun _ h => p.input_notControl (List.mem_append_left _ (hx h)))
      (fun _ h => p.input_notControl (List.mem_append_right _ (hz h)))
  · exact fun _ h => h

private theorem leaf_against (p : KMYPlan site) {a : Nat} {c : ℚ}
    (ha : a ∈ site.left) (hd : a ∉ addr p.rightFull) :
    (Trace.gates (against site.control a p.rightFull c)).Authorized site.rootAuthority := by
  change ∀ g ∈ against site.control a p.rightFull c, Permitted site.rootAuthority g
  apply permitted_of_bounds (e := site.rootAuthority) (W := {q | q ∉ site.rootAuthority.controls})
  · apply safe_against hd
    · intro q hq he
      exact site.controls_apart p.eligible hq (List.mem_append_left _ (he.symm ▸ ha))
    · exact p.legal.toLegal.controlZ
    · exact ctrl_access
    · exact p.parent_access (List.mem_append_left _ ha)
    · exact fun q hq => p.parent_access (List.mem_append_right _ ((p.right_addr q).mp hq))
  · exact writes_against _ _ _ _
      (p.input_notControl (List.mem_append_left _ ha))
      (fun q hq => p.input_notControl (List.mem_append_right _ ((p.right_addr q).mp hq)))
  · exact fun _ h => h

theorem authorized (p : KMYPlan site) : p.trace.Authorized site.rootAuthority := by
  have hfull := full_apart p.legal
  refine ⟨?_,?_,p.leaf_against p.borrowed_mem p.legal.toLegal.zDirty,
    p.leaf_against p.excluded_mem p.legal.highZ,p.binding,p.sum_authorized,p.sum_exact.physical⟩
  · apply p.leaf_product hfull.1
    · exact fun _ hq => (p.left_addr _).mp (src_addr _ hq)
    · exact fun _ hq => (p.right_addr _).mp (src_addr _ hq)
  · apply p.leaf_product hfull.2
    · exact fun _ hq => (p.left_addr _).mp (dst_addr _ hq)
    · exact fun _ hq => (p.right_addr _).mp (dst_addr _ hq)

def provider (p : KMYPlan site) : PhaseProvider site where
  authority := site.rootAuthority
  apart := p.eligible
  dataRoles := PhaseSite.root_data p.eligible
  controlRoles := PhaseSite.root_control_role site
  trace := p.trace
  authorized := p.authorized
  loans := ⟨trivial,trivial,trivial,trivial,p.offer,trivial⟩
  ready s _ := by
    have hclean (u : Bits Nat) : Clean p.sumLayout u := fun q hq => (p.sum_noClean q hq).elim
    simp [trace,Trace.Ready,hclean]
  exact s _ := by
    rw [p.program_eq,run_internalNode p.legal p.equalHalves site.coefficient s]
    simp only [PhaseSite.exponent,p.left_eq,p.right_eq]

theorem provider_noClean (p : KMYPlan site) : p.provider.NoClean := site.root_noClean

theorem provider_support (p : KMYPlan site) :
    ∀ q ∈ p.provider.circuit.usedQubits, q ∈ site.left ++ site.right ∨ q ∈ site.control := by
  intro q hq
  have h := p.provider.admitted_support site.rootSupply (PhaseSite.root_admitted p.eligible) q hq
  simpa [PhaseSite.rootSupply] using h

#print axioms binding
#print axioms sum_exact
#print axioms program_eq
#print axioms authorized
#print axioms provider
#print axioms provider_support

end KMYPlan
end Hybrid
