import ForShor.Lowering.Construct.Synthesis
import ForShor.Lowering.Construct.DirtyToffoli

/-!
# Constructions: rotation-synthesis sites in composition

`Construct/Synthesis.lean` builds one synthesised site: the Clifford+T word language, its exact
matrix over `ℤ[1/√2, i]`, its exact costs, the semantic bridge, and the two contracts of a site
(the word it builds, and the rotation it is priced as). This file composes sites and builds the
two forms a site takes when it is not a bare word on a live qubit:

* **site lists** — a list of synthesised sites composes into one honoured contract, in both the
  construction reading (each site charged its own word's rotations) and the priced reading
  (each site charged its row of the sampled panel);
* **the measured fallback** — the KLMPP form (arXiv:2203.10064 §3.3) as an honoured contract
  over the measured extension `MLowGateX`;
* **the controlled site** — a controlled synthesised rotation, built rather than refused: the
  logical AND of control and target onto one clean helper (Gidney, arXiv:1709.06648, Fig. 2),
  the uncontrolled word on the helper, and the measured uncompute of the AND (Gidney Fig. 3,
  after Jones, arXiv:1212.5069).
-/

namespace ForShor.Lowering.Construct.Synthesis

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X

/-! ## A list of synthesised sites -/

/-- One synthesised site: the qubit, the ideal angle (in units of `π`), the site's `ε`, the
word the synthesiser returned, and the ledger name of its error item. -/
structure SynthSite where
  q : ℕ
  angle : ℚ
  eps : ℚ
  word : Word
  name : String

/-- The error item of a site. -/
def SynthSite.item (s : SynthSite) : ErrorItem := ⟨s.name, ErrUnit.OperatorNorm, s.eps⟩

/-- **The construction of a list of sites**: each site's own word, in order. -/
def seqWordDen : List SynthSite → MLowGate
  | [] => .unitary .id
  | s :: t => .seq (.unitary (lowerWord s.q s.word)) (seqWordDen t)

/-- **The priced form of a list of sites**: each site's ideal rotation, in order. -/
def seqPhaseDen : List SynthSite → MLowGate
  | [] => .unitary .id
  | s :: t => .seq (.unitary (LowGate.Phase s.q s.angle)) (seqPhaseDen t)

section Walks

variable {L : Finset ℕ}

theorem after_seqWordDen : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) →
    MLowGate.after (seqWordDen ss) L = L
  | [], _ => rfl
  | s :: t, h => by
    show MLowGate.after (seqWordDen t) (QubitCount.after (lowerWord s.q s.word) true L) = L
    rw [after_lowerWord s.q s.word L (h s (by simp))]
    exact after_seqWordDen t (fun u hu => h u (by simp [hu]))

theorem after_seqPhaseDen : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) →
    MLowGate.after (seqPhaseDen ss) L = L
  | [], _ => rfl
  | s :: t, h => by
    have hq : s.q ∈ L := h s (by simp)
    have h1 : QubitCount.after (LowGate.Phase s.q s.angle) true L = L := by
      simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
        Finset.singleton_subset_iff, hq]
    show MLowGate.after (seqPhaseDen t) (QubitCount.after (LowGate.Phase s.q s.angle) true L) = L
    rw [h1]
    exact after_seqPhaseDen t (fun u hu => h u (by simp [hu]))

theorem peak_seqWordDen (m : NegationMethod) : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) →
    MLowGate.peakQubitsFor m (seqWordDen ss) L = L.card
  | [], _ => rfl
  | s :: t, h => by
    have hq : s.q ∈ L := h s (by simp)
    show max (MLowGate.peakQubitsFor m (.unitary (lowerWord s.q s.word)) L)
      (MLowGate.peakQubitsFor m (seqWordDen t)
        (MLowGate.after (.unitary (lowerWord s.q s.word)) L)) = L.card
    have h1 : MLowGate.peakQubitsFor m (.unitary (lowerWord s.q s.word)) L = L.card :=
      peakQubitsFor_lowerWord m s.q s.word L hq
    have h2 : MLowGate.after (MLowGate.unitary (lowerWord s.q s.word)) L = L :=
      after_lowerWord s.q s.word L hq
    rw [h1, h2, peak_seqWordDen m t (fun u hu => h u (by simp [hu]))]
    simp

theorem peak_seqPhaseDen (m : NegationMethod) : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) →
    MLowGate.peakQubitsFor m (seqPhaseDen ss) L = L.card
  | [], _ => rfl
  | s :: t, h => by
    have hq : s.q ∈ L := h s (by simp)
    have h1 : MLowGate.peakQubitsFor m (.unitary (LowGate.Phase s.q s.angle)) L = L.card := by
      simp [MLowGate.peakQubitsFor, MLowGate.peak, LowGate.peakQubitsFor, QubitCount.peak,
        LowGate.usedQubits, QubitCount.scratchFor, LowGate.resources, Finset.union_eq_left,
        Finset.singleton_subset_iff, hq]
    have h2 : MLowGate.after (MLowGate.unitary (LowGate.Phase s.q s.angle)) L = L := by
      simp [MLowGate.after, QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
        Finset.singleton_subset_iff, hq]
    show max (MLowGate.peakQubitsFor m (.unitary (LowGate.Phase s.q s.angle)) L)
      (MLowGate.peakQubitsFor m (seqPhaseDen t)
        (MLowGate.after (.unitary (LowGate.Phase s.q s.angle)) L)) = L.card
    rw [h1, h2, peak_seqPhaseDen m t (fun u hu => h u (by simp [hu]))]
    simp

theorem wfM_seqWordDen : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) → wfM (seqWordDen ss) L
  | [], _ => trivial
  | s :: t, h => by
    have hq : s.q ∈ L := h s (by simp)
    refine ⟨wellFormed_lowerWord s.q s.word L hq, ?_⟩
    show wfM (seqWordDen t) (QubitCount.after (lowerWord s.q s.word) true L)
    rw [after_lowerWord s.q s.word L hq]
    exact wfM_seqWordDen t (fun u hu => h u (by simp [hu]))

theorem wfM_seqPhaseDen : ∀ (ss : List SynthSite), (∀ s ∈ ss, s.q ∈ L) → wfM (seqPhaseDen ss) L
  | [], _ => trivial
  | s :: t, h => by
    have hq : s.q ∈ L := h s (by simp)
    have h1 : QubitCount.after (LowGate.Phase s.q s.angle) true L = L := by
      simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
        Finset.singleton_subset_iff, hq]
    refine ⟨?_, ?_⟩
    · show LowGate.usedQubits (LowGate.Phase s.q s.angle) ⊆ L
      simp [LowGate.usedQubits, Finset.singleton_subset_iff, hq]
    · show wfM (seqPhaseDen t) (QubitCount.after (LowGate.Phase s.q s.angle) true L)
      rw [h1]
      exact wfM_seqPhaseDen t (fun u hu => h u (by simp [hu]))

end Walks

theorem toffoli_seqWordDen (m : NegationMethod) :
    ∀ ss : List SynthSite, toffoliCount m (seqWordDen ss) = 0
  | [] => rfl
  | s :: t => by
    show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m)
      (lowerWord s.q s.word)) (resourcesM (shorGateResourceModelFor m) (seqWordDen t))).toffoli = 0
    have h := toffoli_seqWordDen m t
    rw [resources_lowerWord]
    simpa [toffoliCount, GateResources.seq] using h

theorem toffoli_seqPhaseDen (m : NegationMethod) :
    ∀ ss : List SynthSite, toffoliCount m (seqPhaseDen ss) = 0
  | [] => rfl
  | s :: t => by
    have h := toffoli_seqPhaseDen m t
    show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m)
      (LowGate.Phase s.q s.angle))
        (resourcesM (shorGateResourceModelFor m) (seqPhaseDen t))).toffoli = 0
    simpa [toffoliCount, GateResources.seq, LowGate.resources] using h

theorem coherent_seqWordDen : ∀ ss : List SynthSite, coherentM (seqWordDen ss) = true
  | [] => rfl
  | s :: t => by
    show (coherentM (MLowGate.unitary (lowerWord s.q s.word)) && coherentM (seqWordDen t)) = true
    simpa [coherentM] using coherent_seqWordDen t

theorem coherent_seqPhaseDen : ∀ ss : List SynthSite, coherentM (seqPhaseDen ss) = true
  | [] => rfl
  | s :: t => by
    show (coherentM (MLowGate.unitary (LowGate.Phase s.q s.angle))
      && coherentM (seqPhaseDen t)) = true
    simpa [coherentM] using coherent_seqPhaseDen t

theorem adjM_seqWordDen_isSome : ∀ ss : List SynthSite, (adjM (seqWordDen ss)).isSome = true
  | [] => rfl
  | s :: t => by
    have h := adjM_seqWordDen_isSome t
    rcases hh : adjM (seqWordDen t) with _ | b
    · rw [hh] at h; simp at h
    · show (match adjM (MLowGate.unitary (lowerWord s.q s.word)), adjM (seqWordDen t) with
        | some a', some b' => some (MLowGate.seq b' a')
        | _, _ => none).isSome = true
      rw [hh]
      rfl

theorem adjM_seqPhaseDen_isSome : ∀ ss : List SynthSite, (adjM (seqPhaseDen ss)).isSome = true
  | [] => rfl
  | s :: t => by
    have h := adjM_seqPhaseDen_isSome t
    rcases hh : adjM (seqPhaseDen t) with _ | b
    · rw [hh] at h; simp at h
    · show (match adjM (MLowGate.unitary (LowGate.Phase s.q s.angle)), adjM (seqPhaseDen t) with
        | some a', some b' => some (MLowGate.seq b' a')
        | _, _ => none).isSome = true
      rw [hh]
      rfl

theorem errSound_seqWordDen (E : CostEnv) : ∀ (ss : List SynthSite),
    (∀ s ∈ ss, E.errSound [s.item] (.unitary (lowerWord s.q s.word))) →
    E.errSound (ss.map SynthSite.item) (seqWordDen ss)
  | [], _ => E.errSound_id
  | s :: t, h => by
    have h1 := h s (by simp)
    have h2 := errSound_seqWordDen E t (fun u hu => h u (by simp [hu]))
    have h3 := E.errSound_seq h1 h2
    show E.errSound ((s :: t).map SynthSite.item)
      (MLowGate.seq (.unitary (lowerWord s.q s.word)) (seqWordDen t))
    simpa using h3

theorem errSound_seqPhaseDen (E : CostEnv) : ∀ (ss : List SynthSite),
    (∀ s ∈ ss, E.errSound [s.item] (.unitary (LowGate.Phase s.q s.angle))) →
    E.errSound (ss.map SynthSite.item) (seqPhaseDen ss)
  | [], _ => E.errSound_id
  | s :: t, h => by
    have h1 := h s (by simp)
    have h2 := errSound_seqPhaseDen E t (fun u hu => h u (by simp [hu]))
    have h3 := E.errSound_seq h1 h2
    show E.errSound ((s :: t).map SynthSite.item)
      (MLowGate.seq (.unitary (LowGate.Phase s.q s.angle)) (seqPhaseDen t))
    simpa using h3

theorem tSum_seqWordDen (E : CostEnv) : ∀ ss : List SynthSite,
    ((rotationAnglesM (seqWordDen ss)).map E.tOfAngle).sum
      = (ss.map (fun s => ((rotationAngles (lowerWord s.q s.word)).map E.tOfAngle).sum)).sum
  | [] => rfl
  | s :: t => by
    show ((rotationAngles (lowerWord s.q s.word) + rotationAnglesM (seqWordDen t)).map
      E.tOfAngle).sum = _
    rw [Multiset.map_add, Multiset.sum_add, tSum_seqWordDen E t]
    simp

theorem tSum_seqPhaseDen (E : CostEnv) : ∀ ss : List SynthSite,
    ((rotationAnglesM (seqPhaseDen ss)).map E.tOfAngle).sum
      = (ss.map (fun s => E.tOfAngle s.angle)).sum
  | [] => rfl
  | s :: t => by
    show (((rotationAngles (LowGate.Phase s.q s.angle)) + rotationAnglesM (seqPhaseDen t)).map
      E.tOfAngle).sum = _
    rw [Multiset.map_add, Multiset.sum_add, tSum_seqPhaseDen E t]
    simp [rotationAngles]

/-! ## The two composite contracts -/

/-- **The construction composite**: every site's own word, charged its own rotations. -/
def seqWordContract (E : CostEnv) (L : Finset ℕ) (ss : List SynthSite) : CoreContract where
  den := seqWordDen ss
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (seqWordDen ss) L'
  toffoli := 0
  rotations := rotationAnglesM (seqWordDen ss)
  tExact := (ss.map (fun s => ((rotationAngles (lowerWord s.q s.word)).map E.tOfAngle).sum)).sum
  err := ss.map SynthSite.item
  phaseExact := false

/-- **The priced composite**: every site charged `E.tOfAngle` of its ideal angle, which under a
`PricesAtRow` hypothesis is its row of the sampled panel. -/
def seqPhaseContract (E : CostEnv) (L : Finset ℕ) (ss : List SynthSite) : CoreContract where
  den := seqPhaseDen ss
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (seqPhaseDen ss) L'
  toffoli := 0
  rotations := rotationAnglesM (seqPhaseDen ss)
  tExact := (ss.map (fun s => E.tOfAngle s.angle)).sum
  err := ss.map SynthSite.item
  phaseExact := false

/-- **The validator obligation of the construction composite.** -/
theorem honours_seqWordContract (E : CostEnv) (L : Finset ℕ) (ss : List SynthSite)
    (hq : ∀ s ∈ ss, s.q ∈ L)
    (hE : ∀ s ∈ ss, E.errSound [s.item] (.unitary (lowerWord s.q s.word))) :
    Honours E (seqWordContract E L ss) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoli_seqWordDen E.negation ss).symm
      texact_eq := by
        show (ss.map (fun s => ((rotationAngles (lowerWord s.q s.word)).map E.tOfAngle).sum)).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ)
            + ((rotationAnglesM (seqWordDen ss)).map E.tOfAngle).sum
        rw [tSum_seqWordDen E ss]
        push_cast
        ring
      err_sound := errSound_seqWordDen E ss hE }
  peak_def := fun _ => rfl
  live_out := after_seqWordDen ss hq
  coherent_spec := fun _ => coherent_seqWordDen ss
  adjointable_spec := fun _ => ⟨rfl, adjM_seqWordDen_isSome ss⟩
  clean_spec := fun _ => rfl
  wf_den := wfM_seqWordDen ss hq

/-- **The validator obligation of the priced composite.** -/
theorem honours_seqPhaseContract (E : CostEnv) (L : Finset ℕ) (ss : List SynthSite)
    (hq : ∀ s ∈ ss, s.q ∈ L)
    (hE : ∀ s ∈ ss, E.errSound [s.item] (.unitary (LowGate.Phase s.q s.angle))) :
    Honours E (seqPhaseContract E L ss) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoli_seqPhaseDen E.negation ss).symm
      texact_eq := by
        show (ss.map (fun s => E.tOfAngle s.angle)).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ)
            + ((rotationAnglesM (seqPhaseDen ss)).map E.tOfAngle).sum
        rw [tSum_seqPhaseDen E ss]
        push_cast
        ring
      err_sound := errSound_seqPhaseDen E ss hE }
  peak_def := fun _ => rfl
  live_out := after_seqPhaseDen ss hq
  coherent_spec := fun _ => coherent_seqPhaseDen ss
  adjointable_spec := fun _ => ⟨rfl, adjM_seqPhaseDen_isSome ss⟩
  clean_spec := fun _ => rfl
  wf_den := wfM_seqPhaseDen ss hq

/-- **The construction composite, as the composite's claim**: a list of word sites on live qubits
composes into one honoured contract with no Toffoli, no extra qubit, the sites' ledger items in
order, and the charged T the sum of the sites' own charges. The contract is pinned: it is
`seqWordContract`, whose den is `seqWordDen ss`. -/
theorem synthesis_seq (E : CostEnv) (L : Finset ℕ) (ss : List SynthSite)
    (hq : ∀ s ∈ ss, s.q ∈ L)
    (hE : ∀ s ∈ ss, E.errSound [s.item] (.unitary (lowerWord s.q s.word))) :
    Honours E (seqWordContract E L ss)
      ∧ (seqWordContract E L ss).den = seqWordDen ss
      ∧ (seqWordContract E L ss).inLive = L
      ∧ (seqWordContract E L ss).toffoli = 0
      ∧ (seqWordContract E L ss).peak L = L.card
      ∧ (seqWordContract E L ss).err = ss.map SynthSite.item
      ∧ (seqWordContract E L ss).tExact =
          (ss.map (fun s => ((rotationAngles (lowerWord s.q s.word)).map E.tOfAngle).sum)).sum :=
  ⟨honours_seqWordContract E L ss hq hE, rfl, rfl, rfl,
    peak_seqWordDen E.negation ss hq, rfl, rfl⟩

/-- The priced composite's charged T, site by site, when every site is priced at its row. -/
theorem priced_tExact_eq {Role : Type} (f : RoleMethod Role) (E : CostEnv)
    (T : SampledMeanTable) : ∀ (ps : List (Role × SynthSite)),
    (∀ p ∈ ps, PricesAtRow E T (f p.1) p.2.angle p.2.eps) →
    ((ps.map Prod.snd).map (fun s => E.tOfAngle s.angle)).sum
      = (ps.map (fun p => T.meanT (f p.1) (T.row p.2.eps))).sum
  | [], _ => rfl
  | p :: t, h => by
    have h1 := (h p (by simp)).2
    have h2 := priced_tExact_eq f E T t (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons]
    rw [h1, h2]

/-- **The priced composite, as the composite's claim**: with a method assigned to every role
(`uniform m` for one global method, an arbitrary `f` for a per-role assignment) and every site
priced at its row of the sampled panel, the composite charges exactly
`Σ_sites mean_T(method, row(ε))` as an exact rational, with no Toffoli and no extra qubit. The
contract is pinned: it is `seqPhaseContract`, whose den is `seqPhaseDen`. -/
theorem synthesis_priced {Role : Type} (f : RoleMethod Role) (E : CostEnv)
    (T : SampledMeanTable) (L : Finset ℕ) (ps : List (Role × SynthSite))
    (hq : ∀ p ∈ ps, p.2.q ∈ L)
    (hprice : ∀ p ∈ ps, PricesAtRow E T (f p.1) p.2.angle p.2.eps)
    (hE : ∀ p ∈ ps, E.errSound [p.2.item] (.unitary (LowGate.Phase p.2.q p.2.angle))) :
    Honours E (seqPhaseContract E L (ps.map Prod.snd))
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).den = seqPhaseDen (ps.map Prod.snd)
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).inLive = L
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).toffoli = 0
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).peak L = L.card
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).err
          = (ps.map Prod.snd).map SynthSite.item
      ∧ (seqPhaseContract E L (ps.map Prod.snd)).tExact
          = (ps.map (fun p => T.meanT (f p.1) (T.row p.2.eps))).sum := by
  have hq' : ∀ s ∈ ps.map Prod.snd, s.q ∈ L := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hq p hp
  have hE' : ∀ s ∈ ps.map Prod.snd,
      E.errSound [s.item] (.unitary (LowGate.Phase s.q s.angle)) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hE p hp
  exact ⟨honours_seqPhaseContract E L _ hq' hE', rfl, rfl, rfl,
    peak_seqPhaseDen E.negation _ hq', rfl, priced_tExact_eq f E T ps hprice⟩

/-! ## The measured fallback form as a contract -/

/-- The contract of a measured fallback site: the den is the KLMPP form, one measurement, no
Toffoli, the peak is the entry live set (target and ancilla both live), not coherent. -/
def fallbackContract (E : CostEnvX) (q anc : ℕ) (v fb : Word) (L : Finset ℕ) (ε : ℚ)
    (nm : String) : CoreContractX where
  den := fallbackDen q anc v fb
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (fallbackDen q anc v fb) L'
  toffoli := 0
  measurements := 1
  tExact := ((rotationAnglesX (fallbackDen q anc v fb)).map E.tOfAngle).sum
  err := [⟨nm, ErrUnit.OperatorNorm, ε⟩]

section Fallback

variable {q anc : ℕ} {v fb : Word} {L : Finset ℕ}

theorem afterX_fallbackDen (hq : q ∈ L) (ha : anc ∈ L) :
    afterX (fallbackDen q anc v fb) L = L := by
  have hc : QubitCount.after (LowGate.CNOT q anc) true L = L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, hq, ha]
  show QubitCount.after (lowerWord q fb) true
      (insert anc (QubitCount.after (LowGate.CNOT q anc) true
        (QubitCount.after (lowerWord q v) true
          (QubitCount.after (LowGate.CNOT q anc) true L)))) = L
  rw [hc, after_lowerWord q v L hq, hc, Finset.insert_eq_self.mpr ha,
    after_lowerWord q fb L hq]

theorem peakX_fallbackDen (m : NegationMethod) (hq : q ∈ L) (ha : anc ∈ L) :
    peakX m (fallbackDen q anc v fb) L = L.card := by
  have hc : QubitCount.after (LowGate.CNOT q anc) true L = L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, hq, ha]
  have hpc : QubitCount.peak (QubitCount.scratchFor m) (LowGate.CNOT q anc) true L = L.card := by
    simp [QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor, LowGate.resources,
      Finset.union_eq_left, Finset.insert_subset_iff, Finset.singleton_subset_iff, hq, ha]
  have hins : insert anc L = L := Finset.insert_eq_self.mpr ha
  have hwv : QubitCount.after (lowerWord q v) true L = L := after_lowerWord q v L hq
  have hpv : QubitCount.peak (QubitCount.scratchFor m) (lowerWord q v) true L = L.card :=
    peakQubitsFor_lowerWord m q v L hq
  have hpf : QubitCount.peak (QubitCount.scratchFor m) (lowerWord q fb) true L = L.card :=
    peakQubitsFor_lowerWord m q fb L hq
  simp only [fallbackDen, peakX, afterX, MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after,
    LowGate.peakQubitsFor, peakX_condOnLast, afterX_condOnLast, hc, hwv, hins, hpc, hpv, hpf]
  simp

theorem wfX_fallbackDen (hq : q ∈ L) (ha : anc ∈ L) : wfX (fallbackDen q anc v fb) L := by
  have hsub : LowGate.usedQubits (LowGate.CNOT q anc) ⊆ L := by
    simp [LowGate.usedQubits, Finset.insert_subset_iff, Finset.singleton_subset_iff, hq, ha]
  have hc : QubitCount.after (LowGate.CNOT q anc) true L = L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, hq, ha]
  refine ⟨hsub, ?_, ?_, trivial, ?_⟩
  · show QubitCount.WellFormed (lowerWord q v) true
      (QubitCount.after (LowGate.CNOT q anc) true L)
    rw [hc]
    exact wellFormed_lowerWord q v L hq
  · show QubitCount.WellFormed (LowGate.CNOT q anc) true
      (QubitCount.after (lowerWord q v) true (QubitCount.after (LowGate.CNOT q anc) true L))
    rw [hc, after_lowerWord q v L hq]
    exact hsub
  · show QubitCount.WellFormed (lowerWord q fb) true
      (insert anc (QubitCount.after (LowGate.CNOT q anc) true
        (QubitCount.after (lowerWord q v) true
          (QubitCount.after (LowGate.CNOT q anc) true L))))
    rw [hc, after_lowerWord q v L hq, hc, Finset.insert_eq_self.mpr ha]
    exact wellFormed_lowerWord q fb L hq

end Fallback

/-- **The validator obligation of the measured fallback form.** With the target and the ancilla
live and the ledger sound for the form, the fallback contract is honoured: exact construction,
exact cost (no Toffoli, one measurement, the projective and correction words' rotations) and
peak the entry live set. It is not coherent, so `conn_ctrl` and `conn_adj` refuse it. -/
theorem honoursX_fallbackContract (E : CostEnvX) {q anc : ℕ} {v fb : Word} {L : Finset ℕ}
    (ε : ℚ) (nm : String) (hq : q ∈ L) (ha : anc ∈ L)
    (hE : E.errSoundX [⟨nm, ErrUnit.OperatorNorm, ε⟩] (fallbackDen q anc v fb)) :
    HonoursX E (fallbackContract E q anc v fb L ε nm) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (fallbackDen_toffoli E.negation q anc v fb).symm
      texact_eq := by
        show ((rotationAnglesX (fallbackDen q anc v fb)).map E.tOfAngle).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ)
            + ((rotationAnglesX (fallbackDen q anc v fb)).map E.tOfAngle).sum
        push_cast
        ring
      err_sound := hE }
  peak_def := fun _ => rfl
  meas_eq := (fallbackDen_measCount q anc v fb).symm
  live_out := afterX_fallbackDen hq ha
  coherent_spec := fun hc => absurd hc (by simp [fallbackContract])
  clean_spec := fun _ => rfl
  wf_den := wfX_fallbackDen hq ha
  shaped := fallbackDen_shaped q anc v fb

/-- The fallback site's peak is its entry live set: the ancilla is already live. -/
theorem fallbackContract_peak (E : CostEnvX) {q anc : ℕ} {v fb : Word} {L : Finset ℕ}
    (ε : ℚ) (nm : String) (hq : q ∈ L) (ha : anc ∈ L) :
    (fallbackContract E q anc v fb L ε nm).peak L = L.card :=
  peakX_fallbackDen E.negation hq ha

/-! ## The controlled synthesised rotation

A controlled rotation site is BUILT, not refused. `P(a)` conditioned on a control `c` and a
target `t` is `P(a)` applied to `c ∧ t`: compute the logical AND onto one clean helper (Gidney,
arXiv:1709.06648, Fig. 2 — four odd-quarter rotations and one Clifford `S`), run the
UNCONTROLLED synthesised word on the helper, and uncompute the AND by measurement (`H`, measure
and reset, and a Clifford `CZ` on `c` and `t` iff the outcome is `1`; Gidney Fig. 3, after
Jones, arXiv:1212.5069 — no T). The exact cost is therefore **one AND (four T-angles) above the
uncontrolled word, one measurement, and one helper qubit**: the control costs one AND per
rotation site, which is the cost layer's `ctrl_ands = rotations` rule for a controlled leaf. -/

/-- **A controlled synthesised rotation site**, over the measured extension. -/
def controlledSiteDen (r : ExtReg) (c t h : ℕ) (w : Word) : MLowGateX :=
  .seq (.unitary (LowGate.zeroExtend r 1))
    (.seq (.unitary (DirtyToffoli.andCompute c t h))
      (.seq (.unitary (lowerWord h w))
        (.seq (.unitary (LowGate.H h))
          (.seq (.measureReset h)
            (.seq (condOnLast (DirtyToffoli.czGate c t))
              (.unitary (LowGate.zeroDealloc r 1)))))))

/-- **Exact rotation multiset of a controlled site**: the AND's four odd quarters and its
Clifford `S`, plus the word's own rotations, and nothing else — the measured uncompute is
Clifford. -/
theorem rotationAnglesX_controlledSiteDen (r : ExtReg) (c t h : ℕ) (w : Word) :
    rotationAnglesX (controlledSiteDen r c t h w)
      = DirtyToffoli.anglesAnd + rotationAngles (lowerWord h w) := by
  simp [controlledSiteDen, rotationAnglesX, DirtyToffoli.rotationAngles_andCompute,
    rotationAngles, DirtyToffoli.czGate, DirtyToffoli.gseq]

/-- **Exact Toffoli count of a controlled site**: none; the AND is built from Clifford+T. -/
theorem toffoliCountX_controlledSiteDen (m : NegationMethod) (r : ExtReg) (c t h : ℕ)
    (w : Word) : toffoliCountX m (controlledSiteDen r c t h w) = 0 := by
  show (GateResources.seq _ (GateResources.seq
      (LowGate.resources (shorGateResourceModelFor m) (DirtyToffoli.andCompute c t h))
      (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) (lowerWord h w))
        _))).toffoli = 0
  rw [DirtyToffoli.resources_andCompute, resources_lowerWord]
  rfl

/-- **Exactly one measurement** in a controlled site: the AND's uncompute. -/
@[simp] theorem measCount_controlledSiteDen (r : ExtReg) (c t h : ℕ) (w : Word) :
    measCount (controlledSiteDen r c t h w) = 1 := rfl

/-- A controlled site is not coherent: it uncomputes its AND by measurement. The caller that
needs a coherent controlled form must use the measurement-free AND uncompute instead. -/
@[simp] theorem coherentX_controlledSiteDen (r : ExtReg) (c t h : ℕ) (w : Word) :
    coherentX (controlledSiteDen r c t h w) = false := rfl

/-- A controlled site has the `condOnLast` shape the measured extension admits. -/
theorem shapedX_controlledSiteDen (r : ExtReg) (c t h : ℕ) (w : Word) :
    ShapedX (controlledSiteDen r c t h w) :=
  ⟨trivial, trivial, trivial, trivial, trivial, shapedX_condOnLast _, trivial⟩

section ControlledWalks

variable {r : ExtReg} {c t h : ℕ} {L : Finset ℕ} {w : Word}

theorem afterX_controlledSiteDen (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (h1 : c ∈ L) (h2 : t ∈ L) : afterX (controlledSiteDen r c t h w) L = L := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hAnd : QubitCount.after (DirtyToffoli.andCompute c t h) true (insert h L) = insert h L :=
    DirtyToffoli.after_andCompute true (Finset.mem_insert_of_mem h1)
      (Finset.mem_insert_of_mem h2) hin
  have hW : QubitCount.after (lowerWord h w) true (insert h L) = insert h L :=
    after_lowerWord h w _ hin
  have hH : QubitCount.after (LowGate.H h) true (insert h L) = insert h L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
      Finset.singleton_subset_iff, hin]
  have hCz : QubitCount.after (DirtyToffoli.czGate c t) true (insert h L) = insert h L :=
    DirtyToffoli.after_gseq (DirtyToffoli.allPrim_czGates c t) true
      (DirtyToffoli.usedL_czGates_subset (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2))
  have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
  have hdeal : QubitCount.after (LowGate.zeroDealloc r 1) true (insert h L) = L := by
    show QubitCount.move false (QubitCount.allocBits r 1) (insert h L) = L
    rw [halloc, hs]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩
  show QubitCount.after (LowGate.zeroDealloc r 1) true
      (QubitCount.after (DirtyToffoli.czGate c t) true
        (insert h (QubitCount.after (LowGate.H h) true
          (QubitCount.after (lowerWord h w) true
            (QubitCount.after (DirtyToffoli.andCompute c t h) true
              (QubitCount.after (LowGate.zeroExtend r 1) true L)))))) = L
  rw [hmove, hAnd, hW, hH, Finset.insert_eq_self.mpr hin, hCz, hdeal]

theorem peakX_controlledSiteDen (m : NegationMethod) (halloc : QubitCount.allocBits r 1 = {h})
    (hnot : h ∉ L) (h1 : c ∈ L) (h2 : t ∈ L) :
    peakX m (controlledSiteDen r c t h w) L = L.card + 1 := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hcard : (insert h L).card = L.card + 1 := Finset.card_insert_of_notMem hnot
  have hAnd : QubitCount.after (DirtyToffoli.andCompute c t h) true (insert h L) = insert h L :=
    DirtyToffoli.after_andCompute true (Finset.mem_insert_of_mem h1)
      (Finset.mem_insert_of_mem h2) hin
  have hW : QubitCount.after (lowerWord h w) true (insert h L) = insert h L :=
    after_lowerWord h w _ hin
  have hH : QubitCount.after (LowGate.H h) true (insert h L) = insert h L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
      Finset.singleton_subset_iff, hin]
  have hCz : QubitCount.after (DirtyToffoli.czGate c t) true (insert h L) = insert h L :=
    DirtyToffoli.after_gseq (DirtyToffoli.allPrim_czGates c t) true
      (DirtyToffoli.usedL_czGates_subset (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2))
  have hpAnd : QubitCount.peak (QubitCount.scratchFor m) (DirtyToffoli.andCompute c t h) true
      (insert h L) = (insert h L).card :=
    DirtyToffoli.peak_andCompute m (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
      hin
  have hpW : QubitCount.peak (QubitCount.scratchFor m) (lowerWord h w) true (insert h L)
      = (insert h L).card := peakQubitsFor_lowerWord m h w _ hin
  have hpH : QubitCount.peak (QubitCount.scratchFor m) (LowGate.H h) true (insert h L)
      = (insert h L).card := by
    simp [QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor, LowGate.resources,
      Finset.union_eq_left, Finset.singleton_subset_iff, hin]
  have hpCz : QubitCount.peak (QubitCount.scratchFor m) (DirtyToffoli.czGate c t) true
      (insert h L) = (insert h L).card :=
    DirtyToffoli.peak_gseq (DirtyToffoli.allPrim_czGates c t) m true
      (DirtyToffoli.usedL_czGates_subset (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2))
  have hs : QubitCount.move false ({h} : Finset ℕ) (insert h L) = insert h L \ {h} := rfl
  have hdealm : QubitCount.move false (QubitCount.allocBits r 1) (insert h L) = L := by
    rw [halloc, hs]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, by rintro rfl; exact hnot hx⟩
  have hpAlloc : QubitCount.peak (QubitCount.scratchFor m) (LowGate.zeroExtend r 1) true L
      = max L.card (insert h L).card := by
    show max L.card (QubitCount.move true (QubitCount.allocBits r 1) L).card = _
    rw [halloc, hu, Finset.union_singleton]
  have hpDeal : QubitCount.peak (QubitCount.scratchFor m) (LowGate.zeroDealloc r 1) true
      (insert h L) = max (insert h L).card L.card := by
    show max (insert h L).card
      (QubitCount.move false (QubitCount.allocBits r 1) (insert h L)).card = _
    rw [hdealm]
  simp only [controlledSiteDen, peakX, afterX, MLowGate.peakQubitsFor, MLowGate.peak,
    MLowGate.after, LowGate.peakQubitsFor, peakX_condOnLast, afterX_condOnLast]
  rw [hmove, hAnd, hW, hH, Finset.insert_eq_self.mpr hin, hCz, hpAlloc, hpDeal, hpAnd, hpW,
    hpH, hpCz, hcard]
  omega

theorem wfX_controlledSiteDen (halloc : QubitCount.allocBits r 1 = {h}) (hnot : h ∉ L)
    (h1 : c ∈ L) (h2 : t ∈ L) : wfX (controlledSiteDen r c t h w) L := by
  have hu : QubitCount.move true ({h} : Finset ℕ) L = L ∪ {h} := rfl
  have hmove : QubitCount.after (LowGate.zeroExtend r 1) true L = insert h L := by
    show QubitCount.move true (QubitCount.allocBits r 1) L = insert h L
    rw [halloc, hu, Finset.union_singleton]
  have hin : h ∈ insert h L := Finset.mem_insert_self h L
  have hAnd : QubitCount.after (DirtyToffoli.andCompute c t h) true (insert h L) = insert h L :=
    DirtyToffoli.after_andCompute true (Finset.mem_insert_of_mem h1)
      (Finset.mem_insert_of_mem h2) hin
  have hW : QubitCount.after (lowerWord h w) true (insert h L) = insert h L :=
    after_lowerWord h w _ hin
  have hH : QubitCount.after (LowGate.H h) true (insert h L) = insert h L := by
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left,
      Finset.singleton_subset_iff, hin]
  have hCz : QubitCount.after (DirtyToffoli.czGate c t) true (insert h L) = insert h L :=
    DirtyToffoli.after_gseq (DirtyToffoli.allPrim_czGates c t) true
      (DirtyToffoli.usedL_czGates_subset (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2))
  refine ⟨?_, ?_, ?_, ?_, trivial, ?_, ?_⟩
  · have hd : QubitCount.MoveOK true ({h} : Finset ℕ) L = Disjoint ({h} : Finset ℕ) L := rfl
    show QubitCount.MoveOK true (QubitCount.allocBits r 1) L
    rw [halloc, hd]
    exact Finset.disjoint_singleton_left.mpr hnot
  · show QubitCount.WellFormed (DirtyToffoli.andCompute c t h) true
      (QubitCount.after (LowGate.zeroExtend r 1) true L)
    rw [hmove]
    exact DirtyToffoli.wf_andCompute true (Finset.mem_insert_of_mem h1)
      (Finset.mem_insert_of_mem h2) hin
  · show QubitCount.WellFormed (lowerWord h w) true
      (QubitCount.after (DirtyToffoli.andCompute c t h) true
        (QubitCount.after (LowGate.zeroExtend r 1) true L))
    rw [hmove, hAnd]
    exact wellFormed_lowerWord h w _ hin
  · show QubitCount.WellFormed (LowGate.H h) true
      (QubitCount.after (lowerWord h w) true
        (QubitCount.after (DirtyToffoli.andCompute c t h) true
          (QubitCount.after (LowGate.zeroExtend r 1) true L)))
    rw [hmove, hAnd, hW]
    show LowGate.usedQubits (LowGate.H h) ⊆ insert h L
    simp [LowGate.usedQubits, Finset.singleton_subset_iff, hin]
  · show QubitCount.WellFormed (DirtyToffoli.czGate c t) true
      (insert h (QubitCount.after (LowGate.H h) true
        (QubitCount.after (lowerWord h w) true
          (QubitCount.after (DirtyToffoli.andCompute c t h) true
            (QubitCount.after (LowGate.zeroExtend r 1) true L)))))
    rw [hmove, hAnd, hW, hH, Finset.insert_eq_self.mpr hin]
    exact DirtyToffoli.wf_gseq (DirtyToffoli.allPrim_czGates c t) true
      (DirtyToffoli.usedL_czGates_subset (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2))
  · have hd : QubitCount.MoveOK false ({h} : Finset ℕ) (insert h L)
        = (({h} : Finset ℕ) ⊆ insert h L) := rfl
    show QubitCount.MoveOK false (QubitCount.allocBits r 1)
      (QubitCount.after (DirtyToffoli.czGate c t) true
        (insert h (QubitCount.after (LowGate.H h) true
          (QubitCount.after (lowerWord h w) true
            (QubitCount.after (DirtyToffoli.andCompute c t h) true
              (QubitCount.after (LowGate.zeroExtend r 1) true L))))))
    rw [hmove, hAnd, hW, hH, Finset.insert_eq_self.mpr hin, hCz, halloc, hd]
    exact Finset.singleton_subset_iff.mpr hin

end ControlledWalks

/-- The contract of a controlled synthesised rotation: one clean helper, one measurement, the
AND's rotations plus the word's, no Toffoli, not coherent. -/
def controlledSiteContract (E : CostEnvX) (r : ExtReg) (c t h : ℕ) (w : Word) (L : Finset ℕ)
    (ε : ℚ) (nm : String) : CoreContractX where
  den := controlledSiteDen r c t h w
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (controlledSiteDen r c t h w) L'
  toffoli := 0
  measurements := 1
  tExact := E.tOfToffoli * 0
    + ((DirtyToffoli.anglesAnd + rotationAngles (lowerWord h w)).map E.tOfAngle).sum
  err := [⟨nm, ErrUnit.OperatorNorm, ε⟩]

/-- **The validator obligation of a controlled synthesised rotation.** -/
theorem honoursX_controlledSiteContract (E : CostEnvX) {r : ExtReg} {c t h : ℕ} {w : Word}
    {L : Finset ℕ} (ε : ℚ) (nm : String) (halloc : QubitCount.allocBits r 1 = {h})
    (hnot : h ∉ L) (h1 : c ∈ L) (h2 : t ∈ L)
    (hE : E.errSoundX [⟨nm, ErrUnit.OperatorNorm, ε⟩] (controlledSiteDen r c t h w)) :
    HonoursX E (controlledSiteContract E r c t h w L ε nm) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCountX_controlledSiteDen E.negation r c t h w).symm
      texact_eq := by
        show E.tOfToffoli * 0
            + ((DirtyToffoli.anglesAnd + rotationAngles (lowerWord h w)).map E.tOfAngle).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ)
            + ((rotationAnglesX (controlledSiteDen r c t h w)).map E.tOfAngle).sum
        rw [rotationAnglesX_controlledSiteDen]
        push_cast
        ring
      err_sound := hE }
  peak_def := fun _ => rfl
  meas_eq := (measCount_controlledSiteDen r c t h w).symm
  live_out := afterX_controlledSiteDen halloc hnot h1 h2
  coherent_spec := fun hc => absurd hc (by simp [controlledSiteContract])
  clean_spec := fun _ => rfl
  wf_den := wfX_controlledSiteDen halloc hnot h1 h2
  shaped := shapedX_controlledSiteDen r c t h w

/-- **The exact peak of a controlled site**: one clean helper above the live set. -/
theorem peak_controlledSiteContract (E : CostEnvX) {r : ExtReg} {c t h : ℕ} {w : Word}
    {L : Finset ℕ} (ε : ℚ) (nm : String) (halloc : QubitCount.allocBits r 1 = {h})
    (hnot : h ∉ L) (h1 : c ∈ L) (h2 : t ∈ L) :
    (controlledSiteContract E r c t h w L ε nm).peak L = L.card + 1 :=
  peakX_controlledSiteDen E.negation halloc hnot h1 h2

/-- **The exact T of a controlled site**: four T for the AND (its `S` is Clifford, its
uncompute costs no T) above the word's own T count. One AND per rotation site is exactly the
cost layer's controlled-leaf rule. -/
theorem tExact_controlledSiteContract (E : CostEnvX) (H : CliffordTPricing E.toCostEnv)
    (r : ExtReg) (c t h : ℕ) (w : Word) (L : Finset ℕ) (ε : ℚ) (nm : String) :
    (controlledSiteContract E r c t h w L ε nm).tExact = 4 + (tCount w : ℚ) := by
  have hqn : E.tOfAngle (-(1/4)) = 1 := by rw [E.tOfAngle_neg]; exact H.t_quarter
  have h4 : E.tOfAngle (4⁻¹ : ℚ) = 1 := by simpa using H.t_quarter
  have h4n : E.tOfAngle (-4⁻¹ : ℚ) = 1 := by simpa using hqn
  have h2 : E.tOfAngle (2⁻¹ : ℚ) = 0 := by simpa using H.t_half
  have hword : ((rotationAngles (lowerWord h w)).map E.tOfAngle).sum = (tCount w : ℚ) :=
    wordContract_tExact_eq_tCount E.toCostEnv H h w L ε nm
  show E.tOfToffoli * 0
      + ((DirtyToffoli.anglesAnd + rotationAngles (lowerWord h w)).map E.tOfAngle).sum = _
  rw [Multiset.map_add, Multiset.sum_add, hword]
  simp [DirtyToffoli.anglesAnd, h4, h4n, h2]
  norm_num

end ForShor.Lowering.Construct.Synthesis
