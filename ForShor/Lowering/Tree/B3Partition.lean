import ForShor.Lowering.Tree
import ForShor.ShorVerification.Implementation.AF.KickLowerB3
import ForShor.Emit.Reflect.AFKickBoardQ
import ForShor.ShorVerification.Submission.OptIn

namespace ForShor.Lowering.Tree
open Shor Shor.AF.KickBoardQ Shor.AF.KickLower Shor.AF.KRec Shor.AF.KickForm

/-- width-parameterised twin of `j5Roots` (dW workW scrW rounds). -/
def j5RootsW (dataW workW scratchW rounds : ℕ) (coherent : Bool) : List Root :=
  collect <|
    stripRoots .step1 true dataW workW rounds ++ stripRoots .step2 false workW (dataW + 1) rounds ++
    stripRoots .step4 false workW scratchW (2 * rounds) ++ stripRoots .step5 true (dataW + 1) workW rounds ++
    qftRoots .qftData (dataW + 1) (2 * rounds) ++ qftRoots .qftWork workW (2 * rounds) ++
    qftRoots .qftScratch scratchW (4 * rounds) ++ (if coherent then qftRoots .qftExponent rounds 1 else [])

def hybridRowsW (dataW workW : ℕ) : List (KScope × Bool × Bool × ℕ × ℕ × ℕ) :=
  [(.step1, true, true, dataW + 1, workW + 1, 1), (.qftWork, false, false, workW, 0, 1),
   (.qftData, false, false, dataW + 1, 0, 2), (.step2, true, false, workW + 1, dataW + 2, 1),
   (.qftComparator, false, false, dataW + 2, 0, 4), (.qftComparator, false, false, dataW + 1, 0, 2),
   (.hybridSite, true, false, 2, dataW + 2, 1), (.qftComparator, false, false, dataW + 1, 0, 4),
   (.step4, true, false, workW + 1, dataW + 2, 4), (.qftComparator, false, false, workW, 0, 2),
   (.qftComparator, false, false, workW, 0, 2), (.qftWork, false, false, workW, 0, 1),
   (.step5, true, true, dataW + 2, workW + 1, 1)]

def hybridRootsW (dataW workW rounds : ℕ) (coherent : Bool) : List Root :=
  collect <|
    ((hybridRowsW dataW workW).flatMap fun r =>
      if r.2.1 then [Root.mk r.1 false (r.2.2.2.1 - 1) (r.2.2.2.2.1 - 1) false false r.2.2.1 (rounds * r.2.2.2.2.2)]
      else ctRoots r.1 r.2.2.2.1 (rounds * r.2.2.2.2.2)) ++
    (if coherent then qftRoots .qftExponent rounds 1 else [])

def runSites (c : Circuit) (coherent : Bool) (inst : ShorOrderFindingInstance) (m : ℕ) : List Root :=
  let dW := Reference.referenceDataWidth inst
  let wW := Reference.referenceWorkWidth inst m
  let sW := Reference.referenceScratchWidth inst m
  let r := Reference.referenceXWidth inst
  match c with
  | .j5 => j5RootsW dW wW sW r coherent
  | .hybrid => hybridRootsW dW wW r coherent


def isCoherent : SubmissionReadout → Bool
  | .coherent => true
  | .semiclassical => false

def nativeRot (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (s : KScope) : ℕ :=
  (scopedCensus P t (fun u => if u = s then some .b3 else none) rs bigMstar).site

def driverScopes (a : Option AqftDriver) : List KScope :=
  (OptIn.aqftRoles a).filterMap fun (role, _) =>
    if role = "work" then some .qftWork
    else if role = "dataCarry" then some .qftData
    else if role = "scratch" then some .qftScratch else none

def methodScopes (d : FullRunDesign) : List KScope :=
  (if RotationBackend.isMethod d.dataRotations then [KScope.qftData] else []) ++
  (if RotationBackend.isMethod d.workRotations then [KScope.qftWork] else []) ++
  (if RotationBackend.isMethod d.scratchRotations then [KScope.qftScratch] else []) ++
  (if RotationBackend.isMethod d.exponentRotations then [KScope.qftExponent] else []) ++
  (if RotationBackend.isMethod d.comparatorRotations then [KScope.qftComparator] else [])

def stepOwned : Option PhaseBackend → Bool
  | none => false
  | some _ => true

def familyOwned (q : Option QftChoice) : Bool := !OptIn.leavesFamily q

def ownedScope (d : FullRunDesign) (a : Option AqftDriver) (c : Circuit) (readout : SubmissionReadout)
    (s : KScope) : Bool :=
  !(boardScopes c (isCoherent readout)).contains s
  || (driverScopes a).contains s || (methodScopes d).contains s
  || (match s with
      | .step1 => stepOwned d.step1 | .step2 => stepOwned d.step2
      | .step4 => stepOwned d.step4 | .step5 => stepOwned d.step5
      | .qftData => familyOwned d.data | .qftWork => familyOwned d.work
      | .qftScratch => familyOwned d.scratch | .qftExponent => familyOwned d.exponent
      | .qftComparator => familyOwned d.comparator
      | .product | .hybridSite => false)

def b3Scopes (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit)
    (readout : SubmissionReadout) : KScopes :=
  fun s => if ownedScope d a c readout s then none else KScopes.ofDecl false .adaptiveB3 l d s

def b3Sites (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (d : FullRunDesign)
    (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit) (readout : SubmissionReadout) : ℕ :=
  (scopedCensus P t (b3Scopes d a l c readout) rs bigMstar).site

def owned (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (d : FullRunDesign)
    (a : Option AqftDriver) (c : Circuit) (readout : SubmissionReadout) (s : KScope) : ℕ :=
  if ownedScope d a c readout s then nativeRot P t rs s else 0


theorem add_site (a b : KCensus) : (a + b).site = a.site + b.site := rfl
theorem foldl_add_site (l : List KCensus) (a : KCensus) :
    (l.foldl (· + ·) a).site = a.site + (l.map KCensus.site).sum :=
  by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih, add_site]
      simp only [List.map_cons, List.sum_cons]
      omega
theorem sumC_site (l : List KCensus) : (sumC l).site = (l.map KCensus.site).sum :=
  by
    unfold sumC
    rw [foldl_add_site]
    have : ({} : KCensus).site = 0 := rfl
    omega
theorem scaleC_site (n : ℕ) (c : KCensus) : (scaleC n c).site = n * c.site := rfl

/-- per-root contribution -/
def siteContrib (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (auto : ℕ) (r : Root) : ℕ :=
  match σ r.scope with
  | none => 0
  | some f => r.count * (rootC P t (threshold auto f) r).site
theorem scopedCensus_site_list (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes)
    (rs : List Root) (auto : ℕ) :
    (scopedCensus P t σ rs auto).site = (rs.map (siteContrib P t σ auto)).sum :=
  by
    unfold scopedCensus
    rw [sumC_site]
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rcases hσ : σ r.scope with _ | f
      · simp [List.filterMap_cons, hσ, siteContrib, ih]
      · simp [List.filterMap_cons, hσ, siteContrib, scaleC_site, ih]
theorem KScope.mem_all (s : KScope) : s ∈ KScope.all :=
  by cases s <;> simp [KScope.all]
theorem KScope.all_nodup : KScope.all.Nodup :=
  by decide
theorem KScope.all_length : KScope.all.length = 11 := rfl
theorem sum_map_indicator {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (x : α) (hx : x ∈ L) (v : ℕ) :
    (L.map fun s => if s = x then v else 0).sum = v :=
  by
    induction L with
    | nil => simp at hx
    | cons y ys ih =>
      rw [List.nodup_cons] at hL
      obtain ⟨hy, hys⟩ := hL
      rcases List.mem_cons.1 hx with rfl | hxs
      · simp only [List.map_cons, List.sum_cons, if_true]
        have : (ys.map fun s => if s = x then v else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro a ha
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
          have : s ≠ x := fun h => hy (h ▸ hs)
          simp [this]
        omega
      · have hne : x ≠ y := fun h => hy (h ▸ hxs)
        simp only [List.map_cons, List.sum_cons, if_neg (Ne.symm hne)]
        rw [ih hys hxs]
        omega
theorem stepForm_none (dflt : Option Form) : stepForm dflt none = dflt := rfl
theorem familyForm_of_leaves (dflt : Option Form) (q : Option QftChoice)
    (h : OptIn.leavesFamily q = true) : familyForm dflt q = dflt :=
  by
    cases q with
    | none => rfl
    | some q =>
      obtain ⟨b, tg⟩ := q
      cases b
      · rfl
      · simp only [OptIn.leavesFamily, Option.all_some, Bool.and_eq_true] at h
        exact absurd h.1 (by decide)
theorem threshold_b3 (auto : ℕ) : threshold auto .b3 = bigMstar := rfl
theorem scopedCensus_site_split (σ : KScopes) (h : ∀ s, σ s = none ∨ σ s = some .b3)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) :
    (scopedCensus P t σ rs bigMstar).site
      = (KScope.all.map fun s => if σ s = some .b3 then
          (scopedCensus P t (fun u => if u = s then some .b3 else none) rs bigMstar).site else 0).sum :=
  by
    simp only [scopedCensus_site_list]
    -- Step A
    have hA : ∀ s (r : Root), siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar r
        = if r.scope = s then r.count * (rootC P t bigMstar r).site else 0 := by
      intro s r
      by_cases hs : r.scope = s
      · simp [siteContrib, hs, threshold_b3]
      · simp [siteContrib, hs]
    -- Step B
    have hB : ∀ r : Root, siteContrib P t σ bigMstar r
        = (KScope.all.map fun s => if σ s = some .b3 then
            siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar r else 0).sum := by
      intro r
      have h1 : siteContrib P t σ bigMstar r
          = if σ r.scope = some .b3 then r.count * (rootC P t bigMstar r).site else 0 := by
        rcases h r.scope with h0 | h0
        · simp [siteContrib, h0]
        · simp [siteContrib, h0, threshold_b3]
      have h2 : (KScope.all.map fun s => if σ s = some .b3 then
            siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar r else 0)
          = KScope.all.map fun s => if s = r.scope then
              (if σ r.scope = some .b3 then r.count * (rootC P t bigMstar r).site else 0) else 0 := by
        apply List.map_congr_left
        intro s _
        rw [hA]
        by_cases hs : s = r.scope
        · subst hs; simp
        · have : r.scope ≠ s := Ne.symm hs
          simp [hs, this]
      rw [h2, sum_map_indicator KScope.all KScope.all_nodup r.scope (KScope.mem_all _), h1]
    -- Step C
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, ih, hB r]
      have : ∀ s, (if σ s = some .b3 then
            ((r :: rs).map (siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar)).sum else 0)
          = (if σ s = some .b3 then siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar r else 0)
            + (if σ s = some .b3 then
              (rs.map (siteContrib P t (fun u => if u = s then some .b3 else none) bigMstar)).sum else 0) := by
        intro s
        by_cases hs : σ s = some .b3 <;> simp [hs]
      simp only [this]
      rw [List.sum_map_add]


-- N6 (key lemma K)
theorem ofDecl_unowned_b3 (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf)
    (c : Circuit) (readout : SubmissionReadout)
    (hleaf : formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) (s : KScope)
    (hs : ownedScope d a c readout s = false) :
    KScopes.ofDecl false .adaptiveB3 l d s = some .b3 := by
  have stepOwned_eq_false : ∀ {q : Option PhaseBackend}, stepOwned q = false → q = none := by
    intro q h
    cases q with
    | none => rfl
    | some _ => simp [stepOwned] at h
  simp only [ownedScope, Bool.or_eq_false_iff] at hs
  obtain ⟨⟨⟨_, _⟩, _⟩, h4⟩ := hs
  cases s <;> simp only [KScopes.ofDecl, hleaf] <;> dsimp only at h4
  · rw [stepOwned_eq_false h4]; rfl
  · rw [stepOwned_eq_false h4]; rfl
  · rw [stepOwned_eq_false h4]; rfl
  · rw [stepOwned_eq_false h4]; rfl
  all_goals
    first
    | (simp only [familyOwned, Bool.not_eq_false'] at h4
       exact familyForm_of_leaves _ _ h4)

-- N7
theorem b3Scopes_dichotomy (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf)
    (c : Circuit) (readout : SubmissionReadout)
    (hleaf : formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) (s : KScope) :
    (b3Scopes d a l c readout s = none ∨ b3Scopes d a l c readout s = some .b3)
    ∧ (ownedScope d a c readout s = true ↔ b3Scopes d a l c readout s = none) := by
  by_cases h : ownedScope d a c readout s = true
  · have : b3Scopes d a l c readout s = none := by simp [b3Scopes, h]
    simp [h, this]
  · have h' : ownedScope d a c readout s = false := by simpa using h
    have : b3Scopes d a l c readout s = some .b3 := by
      simp only [b3Scopes, h', Bool.false_eq_true, ite_false]
      exact ofDecl_unowned_b3 d a l c readout hleaf s h'
    simp [h', this]

-- N8
theorem owned_arith (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root)
    (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit)
    (readout : SubmissionReadout) (s : KScope)
    (hleaf : formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) :
    owned P t rs d a c readout s ≤ nativeRot P t rs s
    ∧ nativeRot P t rs s - owned P t rs d a c readout s
        = if b3Scopes d a l c readout s = some .b3 then nativeRot P t rs s else 0 := by
  have hd := b3Scopes_dichotomy d a l c readout hleaf s
  unfold owned
  by_cases h : ownedScope d a c readout s = true
  · have h2 : b3Scopes d a l c readout s = none := hd.2.1 h
    simp [h, h2]
  · have h' : ownedScope d a c readout s = false := by simpa using h
    have h2 : b3Scopes d a l c readout s = some .b3 := by
      rcases hd.1 with h3 | h3
      · exact absurd (hd.2.2 h3) h
      · exact h3
    simp [h', h2]

-- N10a
theorem ownedScope_reference (c : Circuit) (readout : SubmissionReadout) (s : KScope) :
    ownedScope FullRunDesign.reference none c readout s
      = !(boardScopes c (isCoherent readout)).contains s := by
  have hd : driverScopes none = [] := rfl
  have hm : methodScopes FullRunDesign.reference = [] := rfl
  unfold ownedScope
  rw [hd, hm]
  cases s <;> simp [stepOwned, familyOwned, OptIn.leavesFamily, FullRunDesign.reference]

-- N10b
theorem sum_all_board (c : Circuit) (readout : SubmissionReadout) (f : KScope → ℕ) :
    (KScope.all.map fun s => if (boardScopes c (isCoherent readout)).contains s then f s else 0).sum
      = ((boardScopes c (isCoherent readout)).map f).sum := by
  cases c <;> cases readout <;>
    simp (config := {decide := true}) [KScope.all, boardScopes] <;> omega

/-! ## Claims -/

-- N9 = C1a, N11 = C1b, N12 = C1c
theorem b3_sites_partition
    (n : ℕ) (hn : inRange n) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hinst : Reference.referenceDataWidth inst = n)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (c : Circuit) (readout : SubmissionReadout)
    (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf)
    (hleaf : AF.KickForm.formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) :
    let rs := runSites c (isCoherent readout) inst m
    b3Sites P t rs d a l c readout
      = (KScope.all.map (fun s => nativeRot P t rs s - owned P t rs d a c readout s)).sum
    ∧ (∀ s, owned P t rs d a c readout s ≤ nativeRot P t rs s)
    ∧ (∀ s, (owned P t rs d a c readout s = 0 ∧ b3Scopes d a l c readout s = some .b3)
          ∨ (owned P t rs d a c readout s = nativeRot P t rs s ∧ b3Scopes d a l c readout s = none)) := by
  intro rs
  have hd : ∀ s, b3Scopes d a l c readout s = none ∨ b3Scopes d a l c readout s = some .b3 :=
    fun s => (b3Scopes_dichotomy d a l c readout hleaf s).1
  refine ⟨?_, fun s => (owned_arith P t rs d a l c readout s hleaf).1, ?_⟩
  · unfold b3Sites
    rw [scopedCensus_site_split _ hd]
    congr 1
    apply List.map_congr_left
    intro s _
    have h2 := (owned_arith P t rs d a l c readout s hleaf).2
    rcases hd s with h | h
    · exact h2.symm
    · exact h2.symm
  · intro s
    have h1 := (b3Scopes_dichotomy d a l c readout hleaf s).2
    rcases hd s with h | h
    · right; exact ⟨by simp [owned, h1.2 h], h⟩
    · left
      have : ownedScope d a c readout s = false := by
        cases ho : ownedScope d a c readout s
        · rfl
        · have := h1.1 ho; simp [h] at this
      exact ⟨by simp [owned, this], h⟩

theorem b3_sites_partition_fullrun
    (n : ℕ) (hn : inRange n) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hinst : Reference.referenceDataWidth inst = n)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (c : Circuit) (readout : SubmissionReadout) (l : PhaseLeaf)
    (hleaf : AF.KickForm.formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) :
    let rs := runSites c (isCoherent readout) inst m
    b3Sites P t rs FullRunDesign.reference none l c readout
      = ((boardScopes c (isCoherent readout)).map (nativeRot P t rs)).sum
    ∧ b3Scopes FullRunDesign.reference none l c readout
        = fun s => if (boardScopes c (isCoherent readout)).contains s then some .b3 else none := by
  intro rs
  have hsc : ∀ s, b3Scopes FullRunDesign.reference none l c readout s
      = if (boardScopes c (isCoherent readout)).contains s then some .b3 else none := by
    intro s
    have hb := ownedScope_reference c readout s
    by_cases hbs : (boardScopes c (isCoherent readout)).contains s = true
    · have ho : ownedScope FullRunDesign.reference none c readout s = false := by simp [hb, hbs]
      simp only [b3Scopes, ho, hbs, Bool.false_eq_true, ite_false, ite_true]
      exact ofDecl_unowned_b3 _ none l c readout hleaf s ho
    · have hbs' : (boardScopes c (isCoherent readout)).contains s = false := by simpa using hbs
      have ho : ownedScope FullRunDesign.reference none c readout s = true := by simp [hb, hbs']
      simp [b3Scopes, ho, hbs']
  refine ⟨?_, funext hsc⟩
  rw [(b3_sites_partition n hn inst m hinst P t c readout FullRunDesign.reference none l hleaf).1,
    ← sum_all_board]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [(owned_arith P t rs FullRunDesign.reference none l c readout s hleaf).2, hsc s]
  by_cases hbs : (boardScopes c (isCoherent readout)).contains s = true <;> simp [hbs]

theorem b3_scopes_eq_ofDecl
    (d : FullRunDesign) (a : Option AqftDriver) (l : PhaseLeaf)
    (c : Circuit) (readout : SubmissionReadout)
    (hleaf : AF.KickForm.formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3)
    (hdrv : OptIn.aqftRoles a = [])
    (hsteps : d.step1 = none ∧ d.step2 = none ∧ d.step4 = none ∧ d.step5 = none)
    (hfam : OptIn.leavesFamily d.data = true ∧ OptIn.leavesFamily d.work = true ∧
            OptIn.leavesFamily d.scratch = true ∧ OptIn.leavesFamily d.exponent = true ∧
            OptIn.leavesFamily d.comparator = true)
    (hmeth : ∀ e ∈ d.rotationFamilies, RotationBackend.isMethod e.2.2 = false) :
    ∀ s, (boardScopes c (isCoherent readout)).contains s = true →
      b3Scopes d a l c readout s = KScopes.ofDecl false .adaptiveB3 l d s := by
  intro s hs
  have hd : driverScopes a = [] := by simp [driverScopes, hdrv]
  have m1 := hmeth ("data", d.data, d.dataRotations) (by simp [FullRunDesign.rotationFamilies])
  have m2 := hmeth ("work", d.work, d.workRotations) (by simp [FullRunDesign.rotationFamilies])
  have m3 := hmeth ("scratch", d.scratch, d.scratchRotations) (by simp [FullRunDesign.rotationFamilies])
  have m4 := hmeth ("exponent", d.exponent, d.exponentRotations) (by simp [FullRunDesign.rotationFamilies])
  have m5 := hmeth ("comparator", d.comparator, d.comparatorRotations) (by simp [FullRunDesign.rotationFamilies])
  simp only at m1 m2 m3 m4 m5
  have hm : methodScopes d = [] := by simp [methodScopes, m1, m2, m3, m4, m5]
  obtain ⟨s1, s2, s4, s5⟩ := hsteps
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfam
  have ho : ownedScope d a c readout s = false := by
    unfold ownedScope
    rw [hd, hm, hs]
    cases s <;> simp [stepOwned, familyOwned, s1, s2, s4, s5, f1, f2, f3, f4, f5]
  simp [b3Scopes, ho]

end ForShor.Lowering.Tree
