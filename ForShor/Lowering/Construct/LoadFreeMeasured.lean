import ForShor.Lowering.Construct.LoadFree
import ForShor.Lowering.Construct.DirtyToffoli

/-!
# Constructions: the load-free site kick with a MEASURED AND uncompute

The coherent load-free site (`Construct/LoadFree.lean`) pays both halves of every AND: the forward
ladder computes a carry and the mirror half gives it back, `2 * siteAnds K W` Toffolis in all.
This file builds the same site with Gidney's measured uncompute (arXiv:1709.06648, Fig. 3): the
forward half computes each carry with the four-T logical AND (`DirtyToffoli.andCompute`) and the
mirror half gives it back by `H`, a measurement that resets the wire, and a Clifford `CZ`
conditioned on the outcome (`X.condOnLast`). Measurement puts the construction in the library's
extended language `Shor.VE2.MLowGateX`, through `Construct/MeasuredX.lean`.

What is proved here, by hand and exactly:

* `toffoliCountX_measuredSite` — **no Toffoli at all**: every AND is the four-T word and every
  uncompute is Clifford. (The coherent site's `2 * siteAnds K W` Toffolis become
  `siteAnds K W` four-T ANDs and `siteAnds K W` measurements.)
* `measCount_measuredSite` — exactly `siteAnds K W` measurements, one per AND.
* `rotationAnglesX_measuredSite` — the exact rotation multiset: `siteAnds K W` copies of the
  AND's five angles, the carry-out's `1/4` turn, and the site wire's `siteTop K W / 4` turn when
  the constant's top three bits are nonzero.
* `tExact_measuredSite` — hence `4 * siteAnds K W + 1 + [siteTop K W odd]` T, under a cost
  environment that prices an exact quarter-turn at one T and a Clifford at none. The Toffoli
  price does not enter: there is no Toffoli.
* `peakX_measuredSite`, `afterX_measuredSite`, `wfX_measuredSite`, `shapedX_measuredSite`,
  `honoursX_siteContract` — the walks and the validator obligation, on a live set that holds the
  construction's wires.

`MeasuredSiteAgreesStmt` is a TARGET, not a theorem: the measured site agrees with the coherent
`LoadFree.siteLow` on every branch, up to the Born factor of its one measurement per AND.
-/

namespace ForShor.Lowering.Construct.LoadFreeMeasured

open Shor Shor.VE2 ForShor.Lowering.Tree Shor.AF Shor.AF.Kick
open ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.LoadFree
open ForShor.Lowering.Construct.DirtyToffoli

/-! ## The construction -/

/-- **The measured uncompute of one AND**: `H` on the carry, a measurement that resets it, and a
Clifford `CZ` on the two controls iff the outcome was `1`. No rotation, no Toffoli, one
measurement. -/
def unAnd (a b t : ℕ) : MLowGateX :=
  .seq (.unitary (LowGate.H t)) (.seq (.measureReset t) (condOnLast (czGate a b)))

/-- One kick gate in the measured site: an AND is computed by the four-T word on the way out and
uncomputed by measurement on the way back; every other gate is itself. -/
def kgX (W : ℕ) (compute : Bool) : KG → MLowGateX
  | .tof a b t => if compute then .unitary (andCompute a b t) else unAnd a b t
  | o => .unitary (gseq [KG.low W o])

/-- A kick gate list in the measured site. -/
def opsX (W : ℕ) (compute : Bool) : List KG → MLowGateX
  | [] => .unitary .id
  | o :: os => .seq (kgX W compute o) (opsX W compute os)

/-- The site kick's positions (`LoadFree.stepP`), one per carry. -/
def steps (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) : List (List KG × List KG) :=
  (List.range (W - 3)).map (stepP K W g c q)

/-- The forward (computing) half of the site kick. -/
def siteFwd (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) : List KG := (steps K W g c q).flatMap (·.1)

/-- The mirror (uncomputing) half of the site kick. -/
def siteBwd (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) : List KG := (steps K W g c q).reverse.flatMap (·.2)

/-- The carry-out's turn, between the halves. -/
def siteMid (W : ℕ) (c : ℕ → ℕ) : List KG :=
  if 1 ≤ W - 3 then [KG.ph (c (W - 3)) (2 ^ W / 8)] else []

/-- The site wire's turn, after the halves. -/
def siteTopOps (K W q : ℕ) : List KG :=
  if siteTop K W ≠ 0 then [KG.ph q (siteTop K W * (2 ^ W / 8))] else []

/-- The library's site kick, in the four pieces the measured form replaces one by one. -/
theorem siteKickOps_split (q K W : ℕ) (g c : ℕ → ℕ) :
    siteKickOps q K W g c
      = siteFwd K W g c q ++ siteMid W c ++ siteBwd K W g c q ++ siteTopOps K W q := rfl

/-- **The measured load-free site**: the forward ladder with four-T ANDs, the carry-out's turn,
the mirror ladder with measured uncomputes, and the site wire's turn. -/
def measuredSite (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) : MLowGateX :=
  .seq (opsX W true (siteFwd K W g c q))
    (.seq (.unitary (lower W (siteMid W c)))
      (.seq (opsX W false (siteBwd K W g c q))
        (.unitary (lower W (siteTopOps K W q)))))

/-! ## Toffolis: none -/

theorem toffoliCountX_seq (m : NegationMethod) (a b : MLowGateX) :
    toffoliCountX m (.seq a b) = toffoliCountX m a + toffoliCountX m b := rfl

theorem toffoliCountX_opsX (m : NegationMethod) (W : ℕ) (cmp : Bool) (l : List KG) :
    toffoliCountX m (opsX W cmp l) = 0 := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      rw [opsX, toffoliCountX_seq, ih, Nat.add_zero]
      cases o with
      | tof a b t =>
          cases cmp with
          | true =>
              show (LowGate.resources (shorGateResourceModelFor m) (andCompute a b t)).toffoli = 0
              rw [resources_andCompute]
          | false =>
              show toffoliCountX m (unAnd a b t) = 0
              rw [unAnd, toffoliCountX_seq, toffoliCountX_seq, toffoliCountX_condOnLast]
              simp [toffoliCountX, resourcesX, czGate, gseq, LowGate.resources,
                GateResources.seq]
      | cnot c t => rfl
      | x q => rfl
      | z q => rfl
      | cz a b =>
          show toffoliCountX m (.unitary (gseq [KG.low W (KG.cz a b)])) = 0
          have h := toffoli_kgLow m W (KG.cz a b)
          show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m)
            (KG.low W (KG.cz a b))) _).toffoli = 0
          simp only [GateResources.seq]
          rw [h]
          rfl
      | ph q n => rfl

/-- **No Toffoli**: every AND of the measured site is the four-T word, every uncompute is
Clifford. -/
theorem toffoliCountX_measuredSite (m : NegationMethod) (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    toffoliCountX m (measuredSite K W g c q) = 0 := by
  rw [measuredSite, toffoliCountX_seq, toffoliCountX_seq, toffoliCountX_seq,
    toffoliCountX_opsX, toffoliCountX_opsX]
  have hmid : toffoliCountX m (.unitary (lower W (siteMid W c))) = 0 := by
    show toffoliCount m (.unitary (lower W (siteMid W c))) = 0
    rw [toffoliCount_lower, siteMid]
    split <;> rfl
  have htop : toffoliCountX m (.unitary (lower W (siteTopOps K W q))) = 0 := by
    show toffoliCount m (.unitary (lower W (siteTopOps K W q))) = 0
    rw [toffoliCount_lower, siteTopOps]
    split <;> rfl
  rw [hmid, htop]

/-! ## Measurements: one per AND -/

theorem measCount_seq (a b : MLowGateX) : measCount (.seq a b) = measCount a + measCount b := rfl

theorem measCount_opsX_true (W : ℕ) (l : List KG) : measCount (opsX W true l) = 0 := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      rw [opsX, measCount_seq, ih, Nat.add_zero]
      cases o <;> rfl

theorem measCount_opsX_false (W : ℕ) (l : List KG) :
    measCount (opsX W false l) = l.countP kgTof := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      rw [opsX, measCount_seq, ih, List.countP_cons]
      cases o <;> simp [kgX, unAnd, measCount, kgTof] <;> omega

theorem countP_siteBwd (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    (siteBwd K W g c q).countP kgTof = siteAnds K W := by
  rw [siteBwd, steps, countP_flatMap, sum_map_reverse, List.map_map, countP_stepP_snd,
    sum_range_step]
  cases h : W - 3 with
  | zero => simp [siteAnds, h]
  | succ k =>
      simp only [siteAnds, h, Nat.succ_ne_zero, if_neg (Nat.succ_ne_zero k)]
      have hw : W - 4 = k := by omega
      rw [hw]
      split <;> omega

theorem countP_siteFwd (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    (siteFwd K W g c q).countP kgTof = siteAnds K W := by
  rw [siteFwd, steps, countP_flatMap, List.map_map, countP_stepP_fst, sum_range_step]
  cases h : W - 3 with
  | zero => simp [siteAnds, h]
  | succ k =>
      simp only [siteAnds, h, Nat.succ_ne_zero, if_neg (Nat.succ_ne_zero k)]
      have hw : W - 4 = k := by omega
      rw [hw]
      split <;> omega

/-- **Exactly one measurement per AND.** -/
theorem measCount_measuredSite (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    measCount (measuredSite K W g c q) = siteAnds K W := by
  have hmid : measCount (.unitary (lower W (siteMid W c))) = 0 := rfl
  have htop : measCount (.unitary (lower W (siteTopOps K W q))) = 0 := rfl
  rw [measuredSite, measCount_seq, measCount_seq, measCount_seq, measCount_opsX_true, hmid,
    htop, measCount_opsX_false, countP_siteBwd]
  omega

/-! ## Rotations -/

theorem rotationAnglesX_seq (a b : MLowGateX) :
    rotationAnglesX (.seq a b) = rotationAnglesX a + rotationAnglesX b := rfl

theorem rotationAnglesX_opsX_true (W : ℕ) (l : List KG) :
    rotationAnglesX (opsX W true l) = (l.countP kgTof) • anglesAnd + rotationAngles (lower W l) := by
  induction l with
  | nil => simp [opsX, rotationAnglesX, rotationAngles, lower, LowGate.sequence]
  | cons o os ih =>
      rw [opsX, rotationAnglesX_seq, ih, List.countP_cons]
      have hlow : rotationAngles (lower W (o :: os))
          = rotationAngles (KG.low W o) + rotationAngles (lower W os) := rfl
      rw [hlow]
      cases o with
      | tof a b t =>
          have h1 : rotationAnglesX (kgX W true (KG.tof a b t)) = anglesAnd := by
            show rotationAnglesX (.unitary (andCompute a b t)) = anglesAnd
            exact rotationAngles_andCompute a b t
          have h2 : rotationAngles (KG.low W (KG.tof a b t)) = 0 := rfl
          rw [h1, h2]
          simp [kgTof, add_smul, succ_nsmul]
          abel
      | cnot c t =>
          have h1 : rotationAnglesX (kgX W true (KG.cnot c t)) = 0 := rfl
          simp [h1, kgTof]
          rfl
      | x q =>
          have h1 : rotationAnglesX (kgX W true (KG.x q)) = 0 := rfl
          simp [h1, kgTof]
          rfl
      | z q =>
          have h1 : rotationAnglesX (kgX W true (KG.z q))
              = rotationAngles (KG.low W (KG.z q)) := by
            show rotationAnglesX (.unitary (gseq [KG.low W (KG.z q)])) = _
            show rotationAngles (KG.low W (KG.z q)) + 0 = _
            simp
          rw [h1]
          simp [kgTof]
          abel
      | cz a b =>
          have h1 : rotationAnglesX (kgX W true (KG.cz a b))
              = rotationAngles (KG.low W (KG.cz a b)) := by
            show rotationAnglesX (.unitary (gseq [KG.low W (KG.cz a b)])) = _
            show rotationAngles (KG.low W (KG.cz a b)) + 0 = _
            simp
          rw [h1]
          simp [kgTof]
          abel
      | ph q n =>
          have h1 : rotationAnglesX (kgX W true (KG.ph q n))
              = rotationAngles (KG.low W (KG.ph q n)) := by
            show rotationAnglesX (.unitary (gseq [KG.low W (KG.ph q n)])) = _
            show rotationAngles (KG.low W (KG.ph q n)) + 0 = _
            simp
          rw [h1]
          simp [kgTof]
          abel

theorem rotationAnglesX_opsX_false (W : ℕ) (l : List KG) :
    rotationAnglesX (opsX W false l) = rotationAngles (lower W l) := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      rw [opsX, rotationAnglesX_seq, ih]
      have hlow : rotationAngles (lower W (o :: os))
          = rotationAngles (KG.low W o) + rotationAngles (lower W os) := rfl
      rw [hlow]
      congr 1
      cases o with
      | tof a b t =>
          show rotationAnglesX (unAnd a b t) = rotationAngles (KG.low W (KG.tof a b t))
          rw [unAnd, rotationAnglesX_seq, rotationAnglesX_seq, rotationAnglesX_condOnLast]
          show (0 : Multiset ℚ) + (0 + rotationAngles (czGate a b)) = 0
          simp [czGate, gseq, rotationAngles]
      | cnot c t => show rotationAngles (KG.low W (KG.cnot c t)) + 0 = _; simp
      | x q => show rotationAngles (KG.low W (KG.x q)) + 0 = _; simp
      | z q => show rotationAngles (KG.low W (KG.z q)) + 0 = _; simp
      | cz a b => show rotationAngles (KG.low W (KG.cz a b)) + 0 = _; simp
      | ph q n => show rotationAngles (KG.low W (KG.ph q n)) + 0 = _; simp

/-- **The exact rotation multiset of the measured site**: one four-T AND per carry, the
carry-out's `1/4` turn, and the site wire's `siteTop / 4` turn when the top bits are nonzero. -/
theorem rotationAnglesX_measuredSite (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (h : 4 ≤ W) :
    rotationAnglesX (measuredSite K W g c q)
      = (siteAnds K W) • anglesAnd
        + ({(1 / 4 : ℚ)} + (if siteTop K W ≠ 0 then {((siteTop K W : ℚ) / 4)} else 0)) := by
  have hsplit := rotationAngles_siteKick q K W g c h
  rw [siteKickOps_split] at hsplit
  have hlow : ∀ l₁ l₂ : List KG,
      rotationAngles (lower W (l₁ ++ l₂))
        = rotationAngles (lower W l₁) + rotationAngles (lower W l₂) := by
    intro l₁ l₂
    rw [rotationAngles_lower, rotationAngles_lower, rotationAngles_lower, List.map_append,
      List.sum_append]
  rw [measuredSite, rotationAnglesX_seq, rotationAnglesX_seq, rotationAnglesX_seq,
    rotationAnglesX_opsX_true, rotationAnglesX_opsX_false, countP_siteFwd]
  show (siteAnds K W) • anglesAnd + rotationAngles (lower W (siteFwd K W g c q))
      + (rotationAngles (lower W (siteMid W c))
        + (rotationAngles (lower W (siteBwd K W g c q))
          + rotationAnglesX (.unitary (lower W (siteTopOps K W q))))) = _
  show (siteAnds K W) • anglesAnd + rotationAngles (lower W (siteFwd K W g c q))
      + (rotationAngles (lower W (siteMid W c))
        + (rotationAngles (lower W (siteBwd K W g c q))
          + rotationAngles (lower W (siteTopOps K W q)))) = _
  rw [hlow, hlow, hlow] at hsplit
  rw [← hsplit]
  abel

/-! ## The T law -/

/-- A cost environment that prices the exact quarter-turns of a Clifford+T target: an odd multiple
of `π/4` is one T, an even one (a Clifford `S`, `Z`) is none. -/
def QuarterPriced (E : CostEnv) : Prop :=
  ∀ k : ℤ, E.tOfAngle ((k : ℚ) / 4) = if k % 2 = 0 then 0 else 1

/-- **The exact T of the measured site**: four per AND, one for the carry-out's turn, and one more
when the constant's top three bits are odd. No Toffoli price enters: there is no Toffoli. -/
theorem tExact_measuredSite (E : CostEnv) (hE : QuarterPriced E) (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ)
    (h : 4 ≤ W) :
    ((rotationAnglesX (measuredSite K W g c q)).map E.tOfAngle).sum
      = (4 * siteAnds K W : ℕ) + 1 + (if siteTop K W % 2 = 1 then 1 else 0) := by
  have hq : E.tOfAngle (1 / 4) = 1 := by
    have := hE 1
    norm_num at this
    exact this
  have hnq : E.tOfAngle (-(1 / 4)) = 1 := by rw [E.tOfAngle_neg, hq]
  have hhalf : E.tOfAngle (1 / 2) = 0 := by
    have := hE 2
    norm_num at this
    exact this
  have hand : ((anglesAnd).map E.tOfAngle).sum = 4 := by
    rw [anglesAnd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    rw [hq, hnq, hhalf]
    norm_num
  have htop : ((if siteTop K W ≠ 0 then ({((siteTop K W : ℚ) / 4)} : Multiset ℚ) else 0).map
      E.tOfAngle).sum = (if siteTop K W % 2 = 1 then 1 else 0) := by
    by_cases h0 : siteTop K W = 0
    · simp [h0]
    · rw [if_pos h0]
      have := hE (siteTop K W : ℤ)
      push_cast at this
      simp only [Multiset.map_singleton, Multiset.sum_singleton]
      rw [this]
      by_cases hp : siteTop K W % 2 = 1
      · have h2 : (siteTop K W : ℤ) % 2 ≠ 0 := by omega
        simp [h2, hp]
      · have h2 : (siteTop K W : ℤ) % 2 = 0 := by omega
        simp [h2, hp]
  rw [rotationAnglesX_measuredSite _ _ _ _ _ h]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, hand, hq, htop]
  push_cast
  ring

/-! ## The walks -/

/-- The wires a kick gate list names. -/
def usedKG (W : ℕ) (l : List KG) : Finset ℕ := usedL (l.map (KG.low W))

/-- Every gate of the list is a primitive (`siteFwd` and `siteBwd` are `cnot` and `tof` only). -/
def PrimKG (W : ℕ) (l : List KG) : Prop := ∀ o ∈ l, isPrim (KG.low W o) = true

theorem usedKG_cons (W : ℕ) (o : KG) (l : List KG) :
    usedKG W (o :: l) = (KG.low W o).usedQubits ∪ usedKG W l := rfl

theorem afterX_seq (a b : MLowGateX) (L : Finset ℕ) :
    afterX (.seq a b) L = afterX b (afterX a L) := rfl

theorem peakX_seq (m : NegationMethod) (a b : MLowGateX) (L : Finset ℕ) :
    peakX m (.seq a b) L = max (peakX m a L) (peakX m b (afterX a L)) := rfl

theorem tof_wires {W a b t : ℕ} {L : Finset ℕ} (h : (KG.low W (KG.tof a b t)).usedQubits ⊆ L) :
    a ∈ L ∧ b ∈ L ∧ t ∈ L := by
  have ha : a ∈ (KG.low W (KG.tof a b t)).usedQubits := by
    show a ∈ (LowGate.Toffoli a b t).usedQubits
    simp [LowGate.usedQubits]
  have hb : b ∈ (KG.low W (KG.tof a b t)).usedQubits := by
    show b ∈ (LowGate.Toffoli a b t).usedQubits
    simp [LowGate.usedQubits]
  have ht : t ∈ (KG.low W (KG.tof a b t)).usedQubits := by
    show t ∈ (LowGate.Toffoli a b t).usedQubits
    simp [LowGate.usedQubits]
  exact ⟨h ha, h hb, h ht⟩

theorem kgX_nontof (W : ℕ) (cmp : Bool) (o : KG) (h : kgTof o = false) :
    kgX W cmp o = .unitary (gseq [KG.low W o]) := by
  cases o <;> first | rfl | exact absurd h (by simp [kgTof])

theorem allPrim_single {g : LowGate} (hp : isPrim g = true) : AllPrim [g] := by
  intro gg hgg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgg
  rw [hgg]
  exact hp

theorem usedL_single_subset {g : LowGate} {L : Finset ℕ} (h : g.usedQubits ⊆ L) :
    usedL [g] ⊆ L := by
  intro x hx
  exact h (by simpa [usedL] using hx)

theorem afterX_kgX (W : ℕ) (cmp : Bool) (o : KG) {L : Finset ℕ}
    (hp : isPrim (KG.low W o) = true) (hsubo : (KG.low W o).usedQubits ⊆ L) :
    afterX (kgX W cmp o) L = L := by
  by_cases ht : kgTof o = true
  · cases o with
    | tof a b t =>
        obtain ⟨ha, hb, ht'⟩ := tof_wires hsubo
        cases cmp with
        | true =>
            show QubitCount.after (andCompute a b t) true L = L
            exact after_andCompute true ha hb ht'
        | false =>
            show afterX (unAnd a b t) L = L
            rw [unAnd, afterX_seq, afterX_seq, afterX_condOnLast]
            have h1 : afterX (.unitary (LowGate.H t)) L = L := by
              show L ∪ (LowGate.H t).usedQubits = L
              simp [LowGate.usedQubits, Finset.union_eq_left.mpr, ht']
            rw [h1]
            have h2 : afterX (.measureReset t) L = L := by
              show insert t L = L
              exact Finset.insert_eq_self.mpr ht'
            rw [h2]
            exact after_gseq (allPrim_czGates a b) true (usedL_czGates_subset ha hb)
    | _ => exact absurd ht (by simp [kgTof])
  · rw [kgX_nontof W cmp o (by simpa using ht)]
    show QubitCount.after (gseq [KG.low W o]) true L = L
    exact after_gseq (allPrim_single hp) true (usedL_single_subset hsubo)

theorem afterX_opsX (W : ℕ) (cmp : Bool) {l : List KG} {L : Finset ℕ} (hp : PrimKG W l)
    (hsub : usedKG W l ⊆ L) : afterX (opsX W cmp l) L = L := by
  induction l generalizing L with
  | nil => rfl
  | cons o os ih =>
      have hsubo : (KG.low W o).usedQubits ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_left _ hx)
      have hsubs : usedKG W os ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_right _ hx)
      rw [opsX, afterX_seq, afterX_kgX W cmp o (hp o (List.mem_cons_self)) hsubo]
      exact ih (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) hsubs

theorem peakX_kgX (m : NegationMethod) (W : ℕ) (cmp : Bool) (o : KG) {L : Finset ℕ}
    (hp : isPrim (KG.low W o) = true) (hsubo : (KG.low W o).usedQubits ⊆ L) :
    peakX m (kgX W cmp o) L = L.card := by
  by_cases ht : kgTof o = true
  · cases o with
    | tof a b t =>
        obtain ⟨ha, hb, ht'⟩ := tof_wires hsubo
        cases cmp with
        | true =>
            show LowGate.peakQubitsFor m (andCompute a b t) L = L.card
            exact peak_andCompute m ha hb ht'
        | false =>
            show peakX m (unAnd a b t) L = L.card
            have h1 : afterX (.unitary (LowGate.H t)) L = L := by
              show L ∪ (LowGate.H t).usedQubits = L
              simp [LowGate.usedQubits, Finset.union_eq_left.mpr, ht']
            have h2 : afterX (.measureReset t) L = L :=
              Finset.insert_eq_self.mpr ht'
            rw [unAnd, peakX_seq, peakX_seq, h1, h2, peakX_condOnLast]
            have hH : peakX m (.unitary (LowGate.H t)) L = L.card := by
              show (L ∪ (LowGate.H t).usedQubits).card + _ = L.card
              simp [LowGate.usedQubits, Finset.union_eq_left.mpr, ht',
                QubitCount.scratchFor, LowGate.resources]
            have hM : peakX m (.measureReset t) L = L.card := by
              show (insert t L).card = L.card
              rw [Finset.insert_eq_self.mpr ht']
            have hCz : LowGate.peakQubitsFor m (czGate a b) L = L.card :=
              peak_gseq (allPrim_czGates a b) m true (usedL_czGates_subset ha hb)
            rw [hH, hM, hCz]
            simp
    | _ => exact absurd ht (by simp [kgTof])
  · rw [kgX_nontof W cmp o (by simpa using ht)]
    show LowGate.peakQubitsFor m (gseq [KG.low W o]) L = L.card
    exact peak_gseq (allPrim_single hp) m true (usedL_single_subset hsubo)

theorem peakX_opsX (m : NegationMethod) (W : ℕ) (cmp : Bool) {l : List KG} {L : Finset ℕ}
    (hp : PrimKG W l) (hsub : usedKG W l ⊆ L) : peakX m (opsX W cmp l) L = L.card := by
  induction l generalizing L with
  | nil => rfl
  | cons o os ih =>
      have hsubo : (KG.low W o).usedQubits ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_left _ hx)
      have hsubs : usedKG W os ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_right _ hx)
      have hp0 := hp o (List.mem_cons_self)
      rw [opsX, peakX_seq, peakX_kgX m W cmp o hp0 hsubo, afterX_kgX W cmp o hp0 hsubo,
        ih (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) hsubs]
      simp

theorem shapedX_opsX (W : ℕ) (cmp : Bool) (l : List KG) : ShapedX (opsX W cmp l) := by
  induction l with
  | nil => trivial
  | cons o os ih =>
      refine ⟨?_, ih⟩
      cases o with
      | tof a b t =>
          cases cmp with
          | true => trivial
          | false => exact ⟨trivial, trivial, shapedX_condOnLast _⟩
      | cnot _ _ | x _ | z _ | cz _ _ | ph _ _ => trivial

theorem wfX_kgX (W : ℕ) (cmp : Bool) (o : KG) {L : Finset ℕ}
    (hp : isPrim (KG.low W o) = true) (hsubo : (KG.low W o).usedQubits ⊆ L) :
    wfX (kgX W cmp o) L := by
  by_cases ht : kgTof o = true
  · cases o with
    | tof a b t =>
        obtain ⟨ha, hb, ht'⟩ := tof_wires hsubo
        cases cmp with
        | true => exact wf_andCompute true ha hb ht'
        | false =>
            have h1 : afterX (.unitary (LowGate.H t)) L = L := by
              show L ∪ (LowGate.H t).usedQubits = L
              simp [LowGate.usedQubits, Finset.union_eq_left.mpr, ht']
            have h2 : afterX (.measureReset t) L = L :=
              Finset.insert_eq_self.mpr ht'
            refine ⟨?_, ?_, ?_⟩
            · show QubitCount.WellFormed (LowGate.H t) true L
              refine (wf_prim (g := LowGate.H t) rfl true L).mpr ?_
              intro x hx
              simp only [LowGate.usedQubits, Finset.mem_singleton] at hx
              rw [hx]
              exact ht'
            · trivial
            · show QubitCount.WellFormed (czGate a b) true _
              rw [h1, h2]
              exact wf_gseq (allPrim_czGates a b) true (usedL_czGates_subset ha hb)
    | _ => exact absurd ht (by simp [kgTof])
  · rw [kgX_nontof W cmp o (by simpa using ht)]
    exact wf_gseq (allPrim_single hp) true (usedL_single_subset hsubo)

theorem wfX_opsX (W : ℕ) (cmp : Bool) {l : List KG} {L : Finset ℕ} (hp : PrimKG W l)
    (hsub : usedKG W l ⊆ L) : wfX (opsX W cmp l) L := by
  induction l generalizing L with
  | nil => trivial
  | cons o os ih =>
      have hsubo : (KG.low W o).usedQubits ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_left _ hx)
      have hsubs : usedKG W os ⊆ L := fun x hx =>
        hsub (by rw [usedKG_cons]; exact Finset.mem_union_right _ hx)
      have hp0 := hp o (List.mem_cons_self)
      refine ⟨wfX_kgX W cmp o hp0 hsubo, ?_⟩
      rw [afterX_kgX W cmp o hp0 hsubo]
      exact ih (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) hsubs

/-! ## The walks of the whole measured site -/

theorem lower_eq_gseq (W : ℕ) (l : List KG) : lower W l = gseq (l.map (KG.low W)) := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      show (KG.low W o) ;; lower W os = _
      rw [ih]
      rfl

theorem primKG_phase (W : ℕ) (l : List KG) (h : ∀ o ∈ l, ∃ x n, o = KG.ph x n) :
    AllPrim (l.map (KG.low W)) := by
  intro gg hgg
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hgg
  obtain ⟨x, n, rfl⟩ := h o ho
  rfl

theorem phase_siteMid (W : ℕ) (c : ℕ → ℕ) : ∀ o ∈ siteMid W c, ∃ x n, o = KG.ph x n := by
  intro o ho
  rw [siteMid] at ho
  split at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    exact ⟨_, _, ho⟩
  · simp at ho

theorem phase_siteTopOps (K W q : ℕ) : ∀ o ∈ siteTopOps K W q, ∃ x n, o = KG.ph x n := by
  intro o ho
  rw [siteTopOps] at ho
  split at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    exact ⟨_, _, ho⟩
  · simp at ho

/-- The wires of the whole site kick are live, and the ladder is primitive. -/
structure SiteFrame (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (L : Finset ℕ) : Prop where
  prim_fwd : PrimKG W (siteFwd K W g c q)
  prim_bwd : PrimKG W (siteBwd K W g c q)
  live : usedKG W (siteKickOps q K W g c) ⊆ L

theorem usedKG_append (W : ℕ) (l₁ l₂ : List KG) :
    usedKG W (l₁ ++ l₂) = usedKG W l₁ ∪ usedKG W l₂ := by
  rw [usedKG, usedKG, usedKG, List.map_append, usedL_append]

theorem afterX_measuredSite {K W : ℕ} {g c : ℕ → ℕ} {q : ℕ} {L : Finset ℕ}
    (h : SiteFrame K W g c q L) : afterX (measuredSite K W g c q) L = L := by
  have hs := h.live
  rw [siteKickOps_split, usedKG_append, usedKG_append, usedKG_append] at hs
  have h1 : usedKG W (siteFwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h2 : usedKG W (siteMid W c) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have h3 : usedKG W (siteBwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have h4 : usedKG W (siteTopOps K W q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_right _ hx)
  have hmid : afterX (.unitary (lower W (siteMid W c))) L = L := by
    show QubitCount.after (lower W (siteMid W c)) true L = L
    rw [lower_eq_gseq]
    exact after_gseq (primKG_phase W _ (phase_siteMid W c)) true h2
  have htop : afterX (.unitary (lower W (siteTopOps K W q))) L = L := by
    show QubitCount.after (lower W (siteTopOps K W q)) true L = L
    rw [lower_eq_gseq]
    exact after_gseq (primKG_phase W _ (phase_siteTopOps K W q)) true h4
  rw [measuredSite, afterX_seq, afterX_seq, afterX_seq,
    afterX_opsX W true h.prim_fwd h1, hmid, afterX_opsX W false h.prim_bwd h3, htop]

/-- **The exact peak of the measured site**: the live set it is entered with. The carries are the
window's, opened by the caller (`KickLower.inWindow`); `peak_inWindow_ge` prices that window. -/
theorem peakX_measuredSite (m : NegationMethod) {K W : ℕ} {g c : ℕ → ℕ} {q : ℕ} {L : Finset ℕ}
    (h : SiteFrame K W g c q L) : peakX m (measuredSite K W g c q) L = L.card := by
  have hs := h.live
  rw [siteKickOps_split, usedKG_append, usedKG_append, usedKG_append] at hs
  have h1 : usedKG W (siteFwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h2 : usedKG W (siteMid W c) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have h3 : usedKG W (siteBwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have h4 : usedKG W (siteTopOps K W q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_right _ hx)
  have hmidA : afterX (.unitary (lower W (siteMid W c))) L = L := by
    show QubitCount.after (lower W (siteMid W c)) true L = L
    rw [lower_eq_gseq]
    exact after_gseq (primKG_phase W _ (phase_siteMid W c)) true h2
  have hmidP : peakX m (.unitary (lower W (siteMid W c))) L = L.card := by
    show LowGate.peakQubitsFor m (lower W (siteMid W c)) L = L.card
    rw [lower_eq_gseq]
    exact peak_gseq (primKG_phase W _ (phase_siteMid W c)) m true h2
  have hbwdA : afterX (opsX W false (siteBwd K W g c q)) L = L :=
    afterX_opsX W false h.prim_bwd h3
  have htopP : peakX m (.unitary (lower W (siteTopOps K W q))) L = L.card := by
    show LowGate.peakQubitsFor m (lower W (siteTopOps K W q)) L = L.card
    rw [lower_eq_gseq]
    exact peak_gseq (primKG_phase W _ (phase_siteTopOps K W q)) m true h4
  rw [measuredSite, peakX_seq, peakX_seq, peakX_seq,
    peakX_opsX m W true h.prim_fwd h1, afterX_opsX W true h.prim_fwd h1, hmidP, hmidA,
    peakX_opsX m W false h.prim_bwd h3, hbwdA, htopP]
  simp

theorem wfX_measuredSite {K W : ℕ} {g c : ℕ → ℕ} {q : ℕ} {L : Finset ℕ}
    (h : SiteFrame K W g c q L) : wfX (measuredSite K W g c q) L := by
  have hs := h.live
  rw [siteKickOps_split, usedKG_append, usedKG_append, usedKG_append] at hs
  have h1 : usedKG W (siteFwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h2 : usedKG W (siteMid W c) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have h3 : usedKG W (siteBwd K W g c q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have h4 : usedKG W (siteTopOps K W q) ⊆ L := fun x hx =>
    hs (Finset.mem_union_right _ hx)
  have hfwdA : afterX (opsX W true (siteFwd K W g c q)) L = L :=
    afterX_opsX W true h.prim_fwd h1
  have hmidA : afterX (.unitary (lower W (siteMid W c))) L = L := by
    show QubitCount.after (lower W (siteMid W c)) true L = L
    rw [lower_eq_gseq]
    exact after_gseq (primKG_phase W _ (phase_siteMid W c)) true h2
  have hbwdA : afterX (opsX W false (siteBwd K W g c q)) L = L :=
    afterX_opsX W false h.prim_bwd h3
  refine ⟨wfX_opsX W true h.prim_fwd h1, ?_⟩
  rw [hfwdA]
  refine ⟨?_, ?_⟩
  · show QubitCount.WellFormed (lower W (siteMid W c)) true L
    rw [lower_eq_gseq]
    exact wf_gseq (primKG_phase W _ (phase_siteMid W c)) true h2
  rw [hmidA]
  refine ⟨wfX_opsX W false h.prim_bwd h3, ?_⟩
  rw [hbwdA]
  show QubitCount.WellFormed (lower W (siteTopOps K W q)) true L
  rw [lower_eq_gseq]
  exact wf_gseq (primKG_phase W _ (phase_siteTopOps K W q)) true h4

theorem shapedX_measuredSite (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    ShapedX (measuredSite K W g c q) :=
  ⟨shapedX_opsX W true _, trivial, shapedX_opsX W false _, trivial⟩

/-! ## The contract -/

/-- The contract of the measured load-free site: no Toffoli, one measurement per AND, the
construction's own rotations, and the live set it is entered with. It is NOT coherent. -/
def siteContract (E : CostEnvX) (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (L : Finset ℕ)
    (e : List ErrorItem) : CoreContractX where
  den := measuredSite K W g c q
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (measuredSite K W g c q) L'
  toffoli := 0
  measurements := siteAnds K W
  tExact := ((rotationAnglesX (measuredSite K W g c q)).map E.tOfAngle).sum
  err := e

/-- **The measured site honours its contract**, with the ledger's judgement for THIS construction
as a hypothesis (never `∀ g, errSoundX [] g`). The site's own angles are exact quarter turns
(`LoadFree.quarterAngles_siteKick` for the two phase gates, `anglesAnd` for the ANDs), so a
channel environment discharges the hypothesis by `errSound_exact`. -/
theorem honoursX_siteContract (E : CostEnvX) {K W : ℕ} {g c : ℕ → ℕ} {q : ℕ} {L : Finset ℕ}
    {e : List ErrorItem} (h : SiteFrame K W g c q L)
    (herr : E.errSoundX e (measuredSite K W g c q)) :
    HonoursX E (siteContract E K W g c q L e) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCountX_measuredSite E.negation K W g c q).symm
      texact_eq := by
        show ((rotationAnglesX (measuredSite K W g c q)).map E.tOfAngle).sum
          = E.tOfToffoli * ((0 : ℕ) : ℚ) + _
        simp [siteContract]
      err_sound := herr }
  peak_def := fun _ => rfl
  meas_eq := (measCount_measuredSite K W g c q).symm
  live_out := afterX_measuredSite h
  coherent_spec := by simp [siteContract]
  clean_spec := fun _ => rfl
  wf_den := wfX_measuredSite h
  shaped := shapedX_measuredSite K W g c q

/-! ## The window the caller opens -/

/-- **A window costs its wires.** `KickLower.inWindow r g` allocates `r`'s qubits before `g` and
releases them after, so the peak of the windowed gate is at least the entry live set together with
that allocation: the clean carries of a kick are charged, never free. -/
theorem peak_inWindow_ge (m : NegationMethod) (r : Reg) (gate : LowGate) (L : Finset ℕ)
    (h : r.width ≠ 0) :
    (L ∪ QubitCount.allocBits (KickLower.windowReg r) r.width).card
      ≤ LowGate.peakQubitsFor m (KickLower.inWindow r gate) L := by
  rw [KickLower.inWindow, if_neg h]
  show _ ≤ max (max L.card (QubitCount.move true (QubitCount.allocBits (KickLower.windowReg r)
    r.width) L).card) _
  refine le_trans ?_ (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  simp [QubitCount.move]

/-! ## The measured site is a channel; the coherent site pays twice

The measured site is not coherent as soon as it has one AND, so no controlled form exists for it
(`conn_ctrl` refuses a node whose `coherent` flag is false). The T law `4 * siteAnds + 1 + [odd]`
belongs to this measured circuit and to no other: the coherent site of `LoadFree` has
`2 * siteAnds` Toffolis, which a four-T Toffoli price turns into `8 * siteAnds + 1 + [odd]`. -/

theorem coherentX_unAnd (a b t : ℕ) : coherentX (unAnd a b t) = false := rfl

theorem coherentX_opsX_true (W : ℕ) (l : List KG) : coherentX (opsX W true l) = true := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      rw [opsX, show coherentX (.seq (kgX W true o) (opsX W true os))
        = (coherentX (kgX W true o) && coherentX (opsX W true os)) from rfl, ih]
      cases o <;> rfl

theorem coherentX_opsX_false (W : ℕ) (l : List KG) :
    coherentX (opsX W false l) = decide (l.countP kgTof = 0) := by
  induction l with
  | nil => rfl
  | cons o os ih =>
      have e : coherentX (opsX W false (o :: os))
          = (coherentX (kgX W false o) && coherentX (opsX W false os)) := rfl
      rw [e, ih, List.countP_cons]
      by_cases ht : kgTof o = true
      · cases o with
        | tof a b t => simp [kgX, coherentX_unAnd, kgTof]
        | _ => exact absurd ht (by simp [kgTof])
      · have hf : kgTof o = false := by simpa using ht
        rw [kgX_nontof W false o hf, hf]
        show (true && _) = _
        simp

/-- **The measured site is coherent exactly when it has no AND.** -/
theorem coherentX_measuredSite (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    coherentX (measuredSite K W g c q) = decide (siteAnds K W = 0) := by
  have hmid : coherentX (.unitary (lower W (siteMid W c))) = true := rfl
  have htop : coherentX (.unitary (lower W (siteTopOps K W q))) = true := rfl
  have e : coherentX (measuredSite K W g c q)
      = (coherentX (opsX W true (siteFwd K W g c q))
        && (coherentX (.unitary (lower W (siteMid W c)))
          && (coherentX (opsX W false (siteBwd K W g c q))
            && coherentX (.unitary (lower W (siteTopOps K W q)))))) := rfl
  rw [e, coherentX_opsX_true, hmid, htop, coherentX_opsX_false, countP_siteBwd]
  simp

/-- **Negative control (semantic shape).** A measured site with at least one AND is not
coherent: its own walk says so, so every `HonoursX` contract over it declares
`coherent = false`. -/
theorem measuredSite_not_coherent (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (h : 0 < siteAnds K W) :
    coherentX (measuredSite K W g c q) = false := by
  rw [coherentX_measuredSite]
  simp [Nat.pos_iff_ne_zero.mp h]

theorem coherent_of_honoursX (E : CostEnvX) {K W : ℕ} {g c : ℕ → ℕ} {q : ℕ} {L : Finset ℕ}
    (h : 0 < siteAnds K W) (cc : CoreContractX) (hd : cc.den = measuredSite K W g c q)
    (hc : HonoursX E cc) : cc.coherent = false := by
  by_contra hne
  have := hc.coherent_spec (by simpa using hne)
  rw [hd, measuredSite_not_coherent K W g c q h] at this
  exact absurd this (by simp)

theorem tSum_siteTail (E : CostEnv) (hE : QuarterPriced E) (K W : ℕ) :
    ((({(1 / 4 : ℚ)} + (if siteTop K W ≠ 0 then {((siteTop K W : ℚ) / 4)} else 0) :
        Multiset ℚ)).map E.tOfAngle).sum = 1 + (if siteTop K W % 2 = 1 then 1 else 0) := by
  have hq : E.tOfAngle (1 / 4) = 1 := by
    have := hE 1
    norm_num at this
    exact this
  have htop : ((if siteTop K W ≠ 0 then ({((siteTop K W : ℚ) / 4)} : Multiset ℚ) else 0).map
      E.tOfAngle).sum = (if siteTop K W % 2 = 1 then 1 else 0) := by
    by_cases h0 : siteTop K W = 0
    · simp [h0]
    · rw [if_pos h0]
      have := hE (siteTop K W : ℤ)
      push_cast at this
      simp only [Multiset.map_singleton, Multiset.sum_singleton]
      rw [this]
      by_cases hp : siteTop K W % 2 = 1
      · have h2 : (siteTop K W : ℤ) % 2 ≠ 0 := by omega
        simp [h2, hp]
      · have h2 : (siteTop K W : ℤ) % 2 = 0 := by omega
        simp [h2, hp]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    hq, htop]

/-- **The coherent site's T, for contrast**: with `2 * siteAnds` Toffolis priced at `t` each, the
coherent circuit costs `2 * t * siteAnds + 1 + [odd]`; at the four-T Toffoli price that is
`8 * siteAnds + 1 + [odd]`, never the `4 * siteAnds` of the measured circuit. -/
theorem tExact_coherentSite (E : CostEnv) (hE : QuarterPriced E) (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ)
    (h : 4 ≤ W) :
    E.tOfToffoli * ((toffoliCount E.negation (.unitary (lower W (siteKickOps q K W g c))) : ℕ) : ℚ)
      + ((rotationAngles (lower W (siteKickOps q K W g c))).map E.tOfAngle).sum
      = E.tOfToffoli * ((2 * siteAnds K W : ℕ) : ℚ) + 1
        + (if siteTop K W % 2 = 1 then 1 else 0) := by
  rw [toffoli_siteKick, rotationAngles_siteKick q K W g c h, tSum_siteTail E hE]
  ring

/-- **The four-T law is for the measured circuit only.** At a four-T Toffoli price, a site with
an AND costs strictly more coherent than measured. -/
theorem coherent_gt_measured_T (E : CostEnv) (hE : QuarterPriced E) (h4 : E.tOfToffoli = 4)
    (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (h : 4 ≤ W) (hp : 0 < siteAnds K W) :
    ((rotationAnglesX (measuredSite K W g c q)).map E.tOfAngle).sum
      < E.tOfToffoli * ((toffoliCount E.negation
          (.unitary (lower W (siteKickOps q K W g c))) : ℕ) : ℚ)
        + ((rotationAngles (lower W (siteKickOps q K W g c))).map E.tOfAngle).sum := by
  rw [tExact_measuredSite E hE K W g c q h, tExact_coherentSite E hE K W g c q h, h4]
  have : (0 : ℚ) < (siteAnds K W : ℚ) := by exact_mod_cast hp
  push_cast
  linarith

/-! ## Concrete ground witnesses at `W = 128` and `W = 16384` (`Shor.Model.qs`) -/

theorem siteAnds_one {W : ℕ} (h : 4 ≤ W) : siteAnds 1 W = W - 3 := by
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have h2 : 1 < 2 ^ (W - 3) := Nat.one_lt_two_pow (by omega)
  have hw : W - 3 ≠ 0 := by omega
  unfold siteAnds
  rw [ite_eq_right hw, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  change (W - 4) + 1 = W - 3
  omega

theorem siteTop_one {W : ℕ} (h : 4 ≤ W) : siteTop 1 W = 0 := by
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have h2 : 1 < 2 ^ (W - 3) := Nat.one_lt_two_pow (by omega)
  unfold siteTop
  rw [Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h2]

theorem siteAnds_1_128 : siteAnds 1 128 = 125 := siteAnds_one (by decide)
theorem siteAnds_1_16384 : siteAnds 1 16384 = 16381 := siteAnds_one (by decide)
theorem siteTop_1_128 : siteTop 1 128 = 0 := siteTop_one (by decide)
theorem siteTop_1_16384 : siteTop 1 16384 = 0 := siteTop_one (by decide)

/-- Ground witness at `W = 128`, `K = 1`: 125 ANDs (all four-T), 0 Toffolis, 125 measurements,
501 T. -/
theorem witness_measuredSite_128 (E : CostEnv) (hE : QuarterPriced E) (g c : ℕ → ℕ) (q : ℕ) :
    toffoliCountX E.negation (measuredSite 1 128 g c q) = 0 ∧
    measCount (measuredSite 1 128 g c q) = 125 ∧
    ((rotationAnglesX (measuredSite 1 128 g c q)).map E.tOfAngle).sum = 501 ∧
    coherentX (measuredSite 1 128 g c q) = false := by
  refine ⟨toffoliCountX_measuredSite E.negation 1 128 g c q, ?_, ?_, ?_⟩
  · rw [measCount_measuredSite, siteAnds_1_128]
  · rw [tExact_measuredSite E hE 1 128 g c q (by decide), siteAnds_1_128, siteTop_1_128]
    norm_num
  · exact measuredSite_not_coherent 1 128 g c q (by rw [siteAnds_1_128]; decide)

/-- Ground witness at `W = 16384`, `K = 1`: 16381 ANDs (all four-T), 0 Toffolis, 16381
measurements, 65525 T. -/
theorem witness_measuredSite_16384 (E : CostEnv) (hE : QuarterPriced E) (g c : ℕ → ℕ) (q : ℕ) :
    toffoliCountX E.negation (measuredSite 1 16384 g c q) = 0 ∧
    measCount (measuredSite 1 16384 g c q) = 16381 ∧
    ((rotationAnglesX (measuredSite 1 16384 g c q)).map E.tOfAngle).sum = 65525 ∧
    coherentX (measuredSite 1 16384 g c q) = false := by
  refine ⟨toffoliCountX_measuredSite E.negation 1 16384 g c q, ?_, ?_, ?_⟩
  · rw [measCount_measuredSite, siteAnds_1_16384]
  · rw [tExact_measuredSite E hE 1 16384 g c q (by decide), siteAnds_1_16384, siteTop_1_16384]
    norm_num
  · exact measuredSite_not_coherent 1 16384 g c q (by rw [siteAnds_1_16384]; decide)

#print axioms toffoliCountX_measuredSite
#print axioms measCount_measuredSite
#print axioms rotationAnglesX_measuredSite
#print axioms tExact_measuredSite
#print axioms honoursX_siteContract
#print axioms witness_measuredSite_128
#print axioms witness_measuredSite_16384

end ForShor.Lowering.Construct.LoadFreeMeasured
