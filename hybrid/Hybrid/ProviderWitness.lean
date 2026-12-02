import Hybrid.PhaseProvider

set_option maxRecDepth 8192

namespace Hybrid.ProviderWitness
open Shor ArithmeticAQFT PhaseProduct.Physical
open PhaseProduct.Physical.Cuccaro PhaseProduct.Physical.KMY

abbrev site : PhaseSite := ⟨"phase-provider/internal-controlled", [0,1,2,3], [4,5,6,7], some 8, -3/32⟩
abbrev k : Option Nat := site.control
abbrev u : Cells Nat := [(0,2)]
abbrev v : Cells Nat := [(4,6),(5,7)]
abbrev x : Cells Nat := u ++ [(1,3)]
abbrev t : ℚ := site.coefficient

theorem apart : site.Apart := by
  simp [PhaseSite.Apart, KMY.Apart]

abbrev root := site.rootAuthority

def sumLayout : Layout Nat := fun q =>
  if q = 1 then .dirty else if q = 3 then .frame else root.role q

abbrev loan : Grant Nat := {dirty := {1}}
abbrev sumAuth := childAuthority root loan sumLayout

private theorem root_role (q : Nat) :
    root.role q = (if q = 8 then .control else if q < 8 then .data else .frame) := by
  simp only [site, PhaseSite.rootAuthority, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, Option.mem_some]
  have h : (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) ↔ q < 8 := by omega
  simp only [h]
  by_cases h8 : q = 8 <;> simp [h8,eq_comm]

private theorem sum_noClean (q : Nat) : sumLayout q ≠ .clean := by
  unfold sumLayout
  rw [root_role]
  split <;> first | decide | split <;> first | decide | split <;> first | decide | split <;> decide

private theorem sum_binding : Binding root loan sumLayout := by
  constructor
  · simp [Grant.WellFormed]
  · intro q hq
    have he : q = 1 := by simpa [loan] using hq
    subst q
    simp [Authority.mayLend, Authority.access, Authority.workspace, PhaseSite.root_control, root_role]
  · intro q hq
    change root.role q ≠ .frame
    by_cases h1 : q = 1
    · simp [h1,root_role]
    · by_cases h3 : q = 3
      · exact (hq (by simp [sumLayout,h3])).elim
      · simpa [sumLayout,h1,h3] using hq
  · intro q hd
    have h1 : q = 1 := by
      by_contra h
      by_cases h3 : q = 3
      · simp [sumLayout,h3] at hd
      · exact site.root_noDirty q (by simpa [sumLayout,h,h3] using hd)
    subst q
    simp [Authority.mayLend, Authority.access, Authority.workspace,
      PhaseSite.root_control, root_role]
  · intro q hc
    exact (sum_noClean q hc).elim
  · intro q hq _
    have h8 : q = 8 := by simpa [PhaseSite.root_control,eq_comm] using hq
    simp [sumLayout,h8,root_role]
  · intro q hq
    exact hq.elim (fun h => (site.root_noClean q h).elim) (fun h => (site.root_noDirty q h).elim)

private theorem sum_offer : StrictOffer root loan sumLayout := by
  constructor
  · simp
  · intro q hq
    have h1 : q = 1 := by simpa [loan] using hq
    simp [sumLayout,h1]

private theorem legal : ReuseLegal k 1 3 u v := by
  constructor
  · constructor <;> simp [k,u,v,Cuccaro.Good]
  all_goals simp [k,u,v]

def sumEffect (l : Layout Nat) (s : Logical l) : ℚ :=
  (radix x * t) * enableBit k (logicalBits l s) *
    total u (logicalBits l s) * total v (logicalBits l s)

def sumProgram : Circuit Nat := dirty k 1 u v (radix x * t)

def trace : Trace Nat :=
  .seq (.gates (product k (src x) (src v) ((1-radix x)*t)))
    (.seq (.gates (product k (dst x) (dst v) ((radix x^2-radix x)*t)))
      (.seq (.gates (against k 1 v (radix x*t*radix u)))
        (.seq (.gates (against k 3 v (radix x*t*radix u)))
          (.call "internal-controlled/sum" loan sumLayout (sumEffect sumLayout) (.gates sumProgram)))))

theorem program_eq : trace.program = internalNode k 1 3 u v t := by
  simp [trace,Trace.program,internalNode,node,reuse,sumProgram,x]

private theorem sum_exact : Exact sumProgram sumLayout (sumEffect sumLayout) := by
  intro s _
  rw [sumProgram,run_dirty legal.toLegal]
  congr 1

private theorem rootAccess (q : Nat) : q ∈ root.access ↔ q < 9 := by
  rw [Authority.access]
  change root.role q ≠ .frame ↔ q < 9
  rw [root_role]
  by_cases h8 : q = 8 <;> by_cases hl : q < 8 <;> simp [h8,hl] <;> omega

private theorem sumAccess (q : Nat) : q ∈ sumAuth.access ↔ q < 9 ∧ q ≠ 3 := by
  change sumLayout q ≠ .frame ↔ _
  unfold sumLayout
  by_cases h1 : q = 1
  · simp [h1]
  · by_cases h3 : q = 3
    · simp [h3]
    · simp only [h1,h3,ite_false]
      exact ⟨fun h => ⟨(rootAccess q).mp h,h3⟩,fun h => (rootAccess q).mpr h.1⟩

private theorem sumControls (q : Nat) : q ∈ sumAuth.controls ↔ q = 8 := by
  constructor
  · rintro (h | h | h)
    · simpa [childAuthority,PhaseSite.root_control,eq_comm] using h
    · change sumLayout q = .control at h
      unfold sumLayout at h
      split at h
      · contradiction
      split at h
      · contradiction
      simpa [eq_comm] using (site.root_control_role q).mp h
    · change root.origin q = .rootControl at h
      by_cases hc : q ∈ site.control
      · simpa [eq_comm] using hc
      · unfold root PhaseSite.rootAuthority at h
        simp [hc] at h
        split at h <;> contradiction
  · intro h
    subst q
    exact Or.inl (by simp [childAuthority,PhaseSite.root_control])

private theorem sum_authorized : (Trace.gates sumProgram).Authorized sumAuth := by
  change ∀ g ∈ sumProgram, Permitted sumAuth g
  apply permitted_of_bounds (e := sumAuth) (W := {q | q ≠ 8})
  · refine safe_dirty legal.toLegal ?_ ?_ ?_ ?_ _
    · intro c hc; have he : c = 8 := by simpa [k,eq_comm] using hc
      simp [sumAccess,he]
    · simp [sumAccess]
    · intro q hq; simp [u] at hq; rw [sumAccess]; omega
    · intro q hq
      simp [v] at hq
      rw [sumAccess]
      omega
  · apply writes_dirty
    · decide
    · intro q hq; simp [u] at hq; change q ≠ 8; omega
    · intro q hq; simp [v] at hq; change q ≠ 8; omega
  · exact fun q hq => (sumControls q).not.mpr hq

private theorem leaf_product (a b : List Nat) (c : ℚ)
    (h : KMY.Apart k a b) (ha : ∀ q ∈ a, q < 8) (hb : ∀ q ∈ b, q < 8) :
    (Trace.gates (product k a b c)).Authorized root := by
  change ∀ g ∈ product k a b c, Permitted root g
  apply permitted_of_bounds (e := root) (W := {q | q < 8})
  · exact safe_product h (by intro q hq; simp [k] at hq; rw [rootAccess]; omega)
      (fun q hq => (rootAccess q).mpr (by have := ha q hq; omega))
      (fun q hq => (rootAccess q).mpr (by have := hb q hq; omega)) c
  · exact writes_product k a b c _ ha hb
  · intro q hq hc
    have he : q = 8 := by simpa [PhaseSite.root_control,eq_comm] using hc
    change q < 8 at hq
    omega

private theorem leaf_against (a : Nat) (ha : a = 1 ∨ a = 3) :
    (Trace.gates (against k a v (radix x*t*radix u))).Authorized root := by
  have hsize : a < 8 := by omega
  have haddr : ∀ q ∈ addr v, q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by
    intro q hq
    simp [v] at hq
    omega
  have hc : ∀ q ∈ k, q = 8 := by intro q hq; simpa [k,eq_comm] using hq
  apply permitted_of_bounds (e := root) (W := {q | q < 8})
  · apply safe_against
    · intro h
      have := haddr a h
      omega
    · intro q h hq
      have := hc q h
      omega
    · intro q h hq
      have := hc q h
      have := haddr q hq
      omega
    · intro q h
      rw [rootAccess,hc q h]
      decide
    · exact (rootAccess a).mpr (by omega)
    · intro q h
      have := haddr q h
      rw [rootAccess]
      omega
  · apply writes_against
    · exact hsize
    · intro q h
      have := haddr q h
      change q < 8
      omega
  · intro q hq hw
    have he : q = 8 := by simpa [PhaseSite.root_control,eq_comm] using hw
    change q < 8 at hq
    omega

theorem authorized : trace.Authorized root := by
  refine ⟨?_,?_,leaf_against 1 (Or.inl rfl),leaf_against 3 (Or.inr rfl),
    sum_binding,sum_authorized,sum_exact.physical⟩
  all_goals
    apply leaf_product
    all_goals simp [k,x,v,u,KMY.src,KMY.dst,KMY.Apart]

def selected : PhaseProvider site where
  authority := root
  apart := apart
  dataRoles := PhaseSite.root_data apart
  controlRoles := PhaseSite.root_control_role site
  trace := trace
  authorized := authorized
  loans := ⟨trivial,trivial,trivial,trivial,sum_offer,trivial⟩
  ready s _ := by
    have hclean (r : Bits Nat) : Clean sumLayout r := fun q hc => (sum_noClean q hc).elim
    simp [trace,Trace.Ready,hclean]
  exact s _ := by
    rw [program_eq,run_internalNode legal (by decide) t s]
    rfl

theorem selected_ket (b : Model.ModelBasis) :
    evalLowCLM selected.circuit (Model.ket b) =
      PhaseProduct.phase 1 (site.exponent (physicalBits b)) • Model.ket b :=
  selected.eval_ket_of_noClean (PhaseSite.root_noClean site) b

theorem selected_support :
    ∀ q ∈ selected.circuit.usedQubits, q ∈ site.left ++ site.right ∨ q ∈ site.control := by
  intro q hq
  have h := selected.admitted_support site.rootSupply (PhaseSite.root_admitted apart) q hq
  simp [PhaseSite.rootSupply] at h ⊢
  omega

theorem missing_loan_rejected : ¬ Binding root ({} : Grant Nat) sumLayout := by
  intro h
  simpa using (h.dirtyGrant 1 rfl).1

theorem input_reuse_occurs : (1:Nat) ∈ loan.dirty ∧ sumLayout 1 = .dirty ∧ root.role 1 = .data :=
  ⟨rfl,rfl,rfl⟩

theorem provider_selected :
    selectPhase site (.checked site selected) = .ok selected :=
  selectPhase_checked site selected

theorem wrong_coefficient_rejected :
    selectPhase {site with coefficient := site.coefficient/2} (.checked site selected) = .error .mismatch :=
  selectPhase_mismatch selected (by intro h; have hq := congrArg PhaseSite.coefficient h; norm_num [site] at hq)

theorem wrong_width_rejected :
    selectPhase {site with right := [4,5,6]} (.checked site selected) = .error .mismatch :=
  selectPhase_mismatch selected (by decide)

theorem wrong_control_rejected :
    selectPhase {site with control := none} (.checked site selected) = .error .mismatch :=
  selectPhase_mismatch selected (by decide)

theorem wrong_occurrence_rejected :
    selectPhase {site with id := "another-site"} (.checked site selected) = .error .mismatch :=
  selectPhase_mismatch selected (by decide)

theorem unsupported_distinct_from_unverified :
    PhaseSelectionError.unsupported "shape" ≠ PhaseSelectionError.unverified "shape" := by decide

#print axioms wrong_coefficient_rejected
#print axioms wrong_width_rejected
#print axioms wrong_control_rejected
#print axioms wrong_occurrence_rejected
#print axioms unsupported_distinct_from_unverified

#print axioms program_eq
#print axioms selected_ket
#print axioms selected_support
#print axioms missing_loan_rejected
#print axioms input_reuse_occurs

end Hybrid.ProviderWitness
