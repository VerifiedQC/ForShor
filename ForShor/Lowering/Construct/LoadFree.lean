import ForShor.Lowering.Construct.Basic
import ForShor.ShorVerification.Implementation.AF.KickLower

/-!
# Constructions: the load-free site kick

The `load_free` leaf kicks the phase-gradient catalyst **without loading it**: the resident
catalyst is kicked in place by `Shor.AF.Kick.siteKickOps`, which is what the library's lowering
emits for a site (`Shor.AF.KickLower.lowKick` at `Realisation.gadget`). This file names that
construction and proves its EXACT costs:

* **Toffolis** (`toffoli_siteKick`): `2 * siteAnds K W`, one AND and one mirror per carry position,
  the lowest position only when the kick constant is odd. The gate list is coherent — a measured
  AND uncompute would carry half of these — so both halves are counted.
* **Rotations** (`rotationAngles_siteKick`): exactly one `1/4` turn on the carry-out, and one
  `siteTop K W / 4` turn on the site wire when the constant's top three bits are nonzero. Every
  angle is a multiple of `1/4` (`quarterAngles_siteKick`): the construction is an exact Clifford+T
  word, so no synthesis error is charged to it.

The phase law is the library's and is not restated: `Kick.SiteKickStmt`
(`Shor.AF.siteKick_gradient`), `Kick.SiteKickLowStmt` (`Shor.AF.siteKick_gradientLow`, the low
`W - 3` qubits the load-free form keeps resident), and the AND bound `Kick.SiteKickAndsStmt`
(`Shor.AF.kick_ands_le`).
-/

namespace ForShor.Lowering.Construct.LoadFree

open Shor ForShor.Lowering.Tree Shor.AF Shor.AF.Kick

/-! ## The construction -/

/-- **The gate list of one load-free site**: the site kick of the turn `θ` on the wire `q`, against
the resident catalyst `lay.cat` and the clean carries `lay.car`. -/
def siteOps (p : KickLower.KParams) (lay : KickLower.KLayout) (q : ℕ) (θ : ℚ) : List KG :=
  siteKickOps q (kConst (θ / 2) p.W 0) p.W (qAt lay.cat.qubits)
    (fun i => qAt lay.car.qubits (i - 1))

/-- **The construction of one load-free site**: that gate list, lowered, inside the carry window. -/
def siteLow (p : KickLower.KParams) (lay : KickLower.KLayout) (q : ℕ) (θ : ℚ) : LowGate :=
  KickLower.inWindow lay.car (lower p.W (siteOps p lay q θ))

/-- The construction is the lowering's own site gate, by definition. -/
theorem siteLow_eq_lowKick (p : KickLower.KParams) (lay : KickLower.KLayout) (q : ℕ) (θ : ℚ) :
    KickLower.lowKick (.gadget p lay) q θ = siteLow p lay q θ := rfl

/-! ## Counting a kick gate list -/

/-- A kick gate that is an AND (or its mirror). -/
def kgTof : KG → Bool
  | .tof _ _ _ => true
  | _ => false

/-- The rotation angles of one kick gate. -/
def kgAngles (W : ℕ) (o : KG) : Multiset ℚ := rotationAngles (KG.low W o)

theorem toffoli_kgLow (m : NegationMethod) (W : ℕ) (o : KG) :
    (LowGate.resources (shorGateResourceModelFor m) (KG.low W o)).toffoli
      = if kgTof o then 1 else 0 := by
  cases o with
  | cnot c t => rfl
  | tof a b t => rfl
  | x q => rfl
  | z q => rfl
  | cz a b =>
      show (LowGate.resources (shorGateResourceModelFor m) (LowGate.CPhase a b 1)).toffoli
        = (if kgTof (KG.cz a b) then 1 else 0)
      rw [show (if kgTof (KG.cz a b) then 1 else 0) = 0 from rfl, LowGate.CPhase]
      split
      · rfl
      · simp [LowGate.resources, GateResources.seq]
  | ph q n => rfl

/-- **The Toffolis of a kick gate list** are its ANDs and mirrors, under every negation method. -/
theorem toffoliCount_lower (m : NegationMethod) (W : ℕ) (ops : List KG) :
    toffoliCount m (.unitary (lower W ops)) = ops.countP kgTof := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
      have ih' : (LowGate.resources (shorGateResourceModelFor m) (lower W os)).toffoli
          = os.countP kgTof := ih
      show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) (KG.low W o))
        (LowGate.resources (shorGateResourceModelFor m) (lower W os))).toffoli = _
      simp only [GateResources.seq]
      rw [ih', toffoli_kgLow, List.countP_cons]
      cases h : kgTof o <;> simp <;> omega

/-- **The rotation angles of a kick gate list** are its gates', in order. -/
theorem rotationAngles_lower (W : ℕ) (ops : List KG) :
    rotationAngles (lower W ops) = (ops.map (kgAngles W)).sum := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
      show rotationAngles (KG.low W o) + rotationAngles (lower W os) = _
      rw [ih, List.map_cons, List.sum_cons]
      rfl

/-- A list's ANDs are the sum of its parts'. -/
theorem countP_flatMap {α : Type} (p : KG → Bool) (f : α → List KG) (l : List α) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.countP_append, ih]

/-- Running a list backwards does not change the sum of its parts. -/
theorem sum_map_reverse {α β : Type} [AddCommMonoid β] (g : α → β) (l : List α) :
    ((l.reverse).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.reverse_cons, List.map_append, List.sum_append, ih]
      simp [add_comm]

/-- A list's angles are the sum of its parts'. -/
theorem angles_flatMap {α : Type} (W : ℕ) (f : α → List KG) (l : List α) :
    ((l.flatMap f).map (kgAngles W)).sum
      = (l.map fun a => ((f a).map (kgAngles W)).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ## The site kick, position by position -/

/-- Position `i` of a site kick: its forward half and its mirror half, as the library builds
them. -/
def stepP (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) (i : ℕ) : List KG × List KG :=
  if i = 0 then
    (if (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 then
      ([KG.tof q (g 0) (c 1)], [KG.tof q (g 0) (c 1), KG.cnot q (g 0)]) else ([], []))
  else if (K % 2 ^ W % 2 ^ (W - 3)).testBit i then
    ([KG.cnot (c i) q, KG.cnot (c i) (g i), KG.tof q (g i) (c (i + 1)),
        KG.cnot (c i) (c (i + 1)), KG.cnot (c i) q],
      [KG.cnot (c i) (c (i + 1)), KG.cnot (c i) q, KG.tof q (g i) (c (i + 1)),
        KG.cnot (c i) q, KG.cnot q (g i)])
  else ([KG.tof (g i) (c i) (c (i + 1))], [KG.tof (g i) (c i) (c (i + 1)), KG.cnot (c i) (g i)])

/-- The top three bits of the kick constant, which ride on the site wire. -/
def siteTop (K W : ℕ) : ℕ := K % 2 ^ W / 2 ^ (W - 3)

/-- **The ANDs of one site kick**: one per carry position above the lowest, and the lowest only
when the kick constant is odd. -/
def siteAnds (K W : ℕ) : ℕ :=
  if W - 3 = 0 then 0
  else (W - 4) + (if (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 then 1 else 0)

/-- The site kick's gate list, with its positions named. -/
theorem siteKickOps_eq (q K W : ℕ) (g c : ℕ → ℕ) :
    siteKickOps q K W g c =
      ((List.range (W - 3)).map (stepP K W g c q)).flatMap (·.1)
        ++ (if 1 ≤ W - 3 then [KG.ph (c (W - 3)) (2 ^ W / 8)] else [])
        ++ ((List.range (W - 3)).map (stepP K W g c q)).reverse.flatMap (·.2)
        ++ (if siteTop K W ≠ 0 then [KG.ph q (siteTop K W * (2 ^ W / 8))] else []) := rfl

theorem sum_range_step (L b : ℕ) :
    ((List.range L).map (fun i => if i = 0 then b else 1)).sum
      = if L = 0 then 0 else b + (L - 1) := by
  cases L with
  | zero => simp
  | succ k =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have h : ((fun i => if i = 0 then b else 1) ∘ Nat.succ) = fun _ => 1 := by
        funext i; simp
      rw [h]
      simp

theorem countP_stepP_fst (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    ((fun a : List KG × List KG => a.1.countP kgTof) ∘ stepP K W g c q)
      = fun i => if i = 0 then (if (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 then 1 else 0) else 1 := by
  funext i
  simp only [Function.comp_apply, stepP]
  split_ifs <;> rfl

theorem countP_stepP_snd (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    ((fun a : List KG × List KG => a.2.countP kgTof) ∘ stepP K W g c q)
      = fun i => if i = 0 then (if (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 then 1 else 0) else 1 := by
  funext i
  simp only [Function.comp_apply, stepP]
  split_ifs <;> rfl

theorem countP_ph (p : Prop) [Decidable p] (x n : ℕ) :
    ((if p then [KG.ph x n] else []).countP kgTof) = 0 := by
  split <;> rfl

/-- **The exact Toffoli count of one site kick.** Every AND is mirrored, so the coherent gate list
the lowering builds carries `2 * siteAnds K W` Toffolis, at every negation method and every
width. -/
theorem toffoli_siteKick (m : NegationMethod) (q K W : ℕ) (g c : ℕ → ℕ) :
    toffoliCount m (.unitary (lower W (siteKickOps q K W g c))) = 2 * siteAnds K W := by
  rw [toffoliCount_lower, siteKickOps_eq]
  simp only [List.countP_append, countP_flatMap, sum_map_reverse, List.map_map,
    countP_stepP_fst, countP_stepP_snd, countP_ph, sum_range_step]
  cases h : W - 3 with
  | zero => simp [siteAnds, h]
  | succ k =>
      simp only [siteAnds, h, Nat.succ_ne_zero, if_neg (Nat.succ_ne_zero k)]
      have hw : W - 4 = k := by omega
      rw [hw]
      split <;> omega

/-! ## The rotation angles -/

theorem angles_stepP_fst (W K : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    ((fun a : List KG × List KG => (a.1.map (kgAngles W)).sum) ∘ stepP K W g c q)
      = fun _ => (0 : Multiset ℚ) := by
  funext i
  simp only [Function.comp_apply, stepP]
  split_ifs <;> rfl

theorem angles_stepP_snd (W K : ℕ) (g c : ℕ → ℕ) (q : ℕ) :
    ((fun a : List KG × List KG => (a.2.map (kgAngles W)).sum) ∘ stepP K W g c q)
      = fun _ => (0 : Multiset ℚ) := by
  funext i
  simp only [Function.comp_apply, stepP]
  split_ifs <;> rfl

/-- The kick's phase gate on the carry-out is a `T`: one quarter turn, at every `W ≥ 3`. -/
theorem angle_carryOut (W x : ℕ) (h : 3 ≤ W) :
    kgAngles W (KG.ph x (2 ^ W / 8)) = {(1 / 4 : ℚ)} := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 3 := ⟨W - 3, by omega⟩
  have hd : (2 : ℕ) ^ (k + 3) / 8 = 2 ^ k := by
    rw [pow_add]
    omega
  have hq : ((2 : ℚ)) ^ (k + 3) = 2 ^ k * 8 := by
    rw [pow_add]
    norm_num
  show ({(2 * ((2 ^ (k + 3) / 8 : ℕ) : ℚ) / 2 ^ (k + 3))} : Multiset ℚ) = _
  rw [hd, hq]
  congr 1
  push_cast
  have hk : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp
  ring

/-- The kick's phase gate on the site wire is `siteTop / 4`. -/
theorem angle_top (W x t : ℕ) (h : 3 ≤ W) :
    kgAngles W (KG.ph x (t * (2 ^ W / 8))) = {((t : ℚ) / 4)} := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 3 := ⟨W - 3, by omega⟩
  have hd : (2 : ℕ) ^ (k + 3) / 8 = 2 ^ k := by
    rw [pow_add]
    omega
  have hq : ((2 : ℚ)) ^ (k + 3) = 2 ^ k * 8 := by
    rw [pow_add]
    norm_num
  show ({(2 * ((t * (2 ^ (k + 3) / 8) : ℕ) : ℚ) / 2 ^ (k + 3))} : Multiset ℚ) = _
  rw [hd, hq]
  congr 1
  push_cast
  have hk : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp
  ring

/-- **The exact rotation multiset of one site kick**: one `1/4` turn on the carry-out and, when the
constant's top three bits are nonzero, one `siteTop / 4` turn on the site wire. Nothing else in the
gate list is a rotation. -/
theorem rotationAngles_siteKick (q K W : ℕ) (g c : ℕ → ℕ) (h : 4 ≤ W) :
    rotationAngles (lower W (siteKickOps q K W g c))
      = {(1 / 4 : ℚ)} + (if siteTop K W ≠ 0 then {((siteTop K W : ℚ) / 4)} else 0) := by
  rw [rotationAngles_lower, siteKickOps_eq]
  simp only [List.map_append, List.sum_append, angles_flatMap, sum_map_reverse,
    List.map_map, angles_stepP_fst, angles_stepP_snd]
  rw [if_pos (show 1 ≤ W - 3 by omega)]
  by_cases ht : siteTop K W ≠ 0
  · rw [if_pos ht, if_pos ht]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [angle_carryOut W _ (by omega), angle_top W _ _ (by omega)]
    simp
  · rw [if_neg ht, if_neg ht]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [angle_carryOut W _ (by omega)]
    simp

/-- Every angle of the construction is a multiple of `1/4`: an exact Clifford+T word, charged no
synthesis error. -/
theorem quarterAngles_siteKick (q K W : ℕ) (g c : ℕ → ℕ) (h : 4 ≤ W) :
    ∀ a ∈ rotationAngles (lower W (siteKickOps q K W g c)), ∃ j : ℤ, a = (j : ℚ) / 4 := by
  intro a ha
  rw [rotationAngles_siteKick q K W g c h] at ha
  simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
  rcases ha with ha | ha
  · exact ⟨1, by rw [ha]; norm_num⟩
  · by_cases ht : siteTop K W ≠ 0
    · rw [if_pos ht, Multiset.mem_singleton] at ha
      exact ⟨(siteTop K W : ℤ), by rw [ha]; push_cast; ring⟩
    · rw [if_neg ht] at ha
      simp at ha

/-- The carry window changes no Toffoli: it only marks the carries live while the kick runs. -/
theorem toffoli_inWindow (m : NegationMethod) (r : Reg) (gate : LowGate) :
    toffoliCount m (.unitary (KickLower.inWindow r gate)) = toffoliCount m (.unitary gate) := by
  unfold KickLower.inWindow
  split
  · rfl
  · simp [toffoliCount, resourcesM, LowGate.resources, GateResources.seq,
      shorGateResourceModelFor, shorGateResourceModel]

/-- The carry window charges no rotation. -/
theorem rotationAngles_inWindow (r : Reg) (gate : LowGate) :
    rotationAngles (KickLower.inWindow r gate) = rotationAngles gate := by
  unfold KickLower.inWindow
  split
  · rfl
  · simp [rotationAngles]

/-- **The exact Toffoli count of the construction the lowering emits for one load-free site.** -/
theorem toffoli_siteLow (m : NegationMethod) (p : KickLower.KParams) (lay : KickLower.KLayout)
    (q : ℕ) (θ : ℚ) :
    toffoliCount m (.unitary (siteLow p lay q θ))
      = 2 * siteAnds (kConst (θ / 2) p.W 0) p.W := by
  rw [siteLow, toffoli_inWindow, siteOps, toffoli_siteKick]

/-- **The exact rotation multiset of the construction the lowering emits for one load-free
site**: one `T` on the carry-out and one `siteTop / 4` turn on the site wire when the constant's
top three bits are nonzero. -/
theorem rotationAngles_siteLow (p : KickLower.KParams) (lay : KickLower.KLayout) (q : ℕ) (θ : ℚ)
    (h : 4 ≤ p.W) :
    rotationAngles (siteLow p lay q θ)
      = {(1 / 4 : ℚ)} + (if siteTop (kConst (θ / 2) p.W 0) p.W ≠ 0
          then {((siteTop (kConst (θ / 2) p.W 0) p.W : ℚ) / 4)} else 0) := by
  rw [siteLow, rotationAngles_inWindow, siteOps, rotationAngles_siteKick _ _ _ _ _ h]

end ForShor.Lowering.Construct.LoadFree
