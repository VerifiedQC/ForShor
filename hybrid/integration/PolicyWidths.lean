import PolicyCore
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Arith
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# Site fit by widths only (adapter lemma 14)

`CoreSitesFit L ctx pl` checks `PoolFit` on every root and middle call of the core, which re-checks
list disjointness of the operands and pools at every Cooley–Tukey split. Under `CorePools` the
disjointness is automatic, and only the capacity condition on the operand widths remains.

* `ctSplitWidths n`: the operand widths of the split family of `scaledCT` on a register of width
  `n` (`ctSplits_map_siteWidth`); `ctSplitWidthsFast n` lists the same pairs level by level, each
  level holding at most the two sizes `⌊n/2^j⌋`, `⌈n/2^j⌉` (`mem_ctSplitWidthsFast`).
* `coreSiteWidths d w v`: the operand widths of every root and middle call of the core, for data
  width `d`, work width `w` and 2-adic valuation `v` of `N` (`highWork` width), deduplicated.
* `WidthFit L S nx nz`: pools of sizes `nx`, `nz` hold the sign bit and `L.need` at
  the grown widths of every listed pair; it is `PoolFit` without the disjointness clauses.
* `coreSitesFit_iff_widthFit`: under `CorePools`, `CoreSitesFit L ctx pl` iff
  `WidthFit L (coreSiteWidths d w v) |pl.X| |pl.Z|` (premises `0 < w`, `v ≤ w`).
* `approxSitesFit_iff_widthFit`: the same for the approximate-CT retained terms.
* `widthFit_iff_poolNeed`: `WidthFit` is two numeral comparisons against `poolNeed L S`, which
  is computed by the fuel recursion `reserveBudgetD` (`poolNeed_eq_budget`) and so is
  kernel-decidable.
* `canonicalPools ctx nx nz`: the prefixes of `data.reserve.drop 1` and `work.reserve.drop 1`;
  `canonicalPools_corePools` proves `CorePools` for them structurally (no list check), and
  `canonicalPools_coreSitesFit` turns a width-only fit into `CorePools ∧ CoreSitesFit`.
-/

namespace Hybrid

open Shor ArithmeticAQFT

/-! ## Width lists -/

/-- Operand widths of a site. -/
def siteWidth (p : Reg × Reg) : ℕ × ℕ := (regSize p.1, regSize p.2)

/-- The operand widths of `ctSplitsFuel f r` for `regSize r = n`, by the same recursion. -/
def ctSplitWidthsFuel : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, n =>
    if n ≤ 1 then []
    else (n / 2, n - n / 2) :: (ctSplitWidthsFuel f (n - n / 2) ++ ctSplitWidthsFuel f (n / 2))

/-- The operand widths of the split family of a CT on `n` qubits (with repetitions). -/
def ctSplitWidths (n : ℕ) : List (ℕ × ℕ) := ctSplitWidthsFuel n n

theorem ctSplitsFuel_map_siteWidth (f : ℕ) (r : Reg) :
    (ctSplitsFuel f r).map siteWidth = ctSplitWidthsFuel f (regSize r) := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    by_cases h : regSize r ≤ 1
    · simp [ctSplitsFuel, ctSplitWidthsFuel, h]
    · simp [ctSplitsFuel, ctSplitWidthsFuel, h, ih, siteWidth]

theorem ctSplits_map_siteWidth (r : Reg) :
    (ctSplits r).map siteWidth = ctSplitWidths (regSize r) :=
  ctSplitsFuel_map_siteWidth _ r

/-- The two halves of a split node of width `m` (none for `m ≤ 1`). -/
def halves (m : ℕ) : List ℕ := if m ≤ 1 then [] else [m / 2, m - m / 2]

/-- Duplicate-free accumulation (first occurrence kept, order reversed). -/
def dedupInto {α : Type} [DecidableEq α] : List α → List α → List α
  | acc, [] => acc
  | acc, a :: l => dedupInto (if a ∈ acc then acc else a :: acc) l

theorem mem_dedupInto {α : Type} [DecidableEq α] (b : α) :
    ∀ (l acc : List α), b ∈ dedupInto acc l ↔ b ∈ acc ∨ b ∈ l := by
  intro l
  induction l with
  | nil => intro acc; simp [dedupInto]
  | cons a l ih =>
    intro acc
    rw [dedupInto, ih]
    by_cases ha : a ∈ acc
    · simp only [ha, ite_true, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ ha)
        · exact Or.inr h
    · simp only [ha, ite_false, List.mem_cons]
      tauto

/-- The node sizes of the next level of a CT halving tree. -/
def nextSizes (S : List ℕ) : List ℕ := dedupInto [] (S.flatMap halves)

theorem mem_nextSizes {S : List ℕ} {s : ℕ} :
    s ∈ nextSizes S ↔ ∃ m ∈ S, ¬ m ≤ 1 ∧ (s = m / 2 ∨ s = m - m / 2) := by
  simp only [nextSizes, mem_dedupInto, List.not_mem_nil, false_or, List.mem_flatMap, halves]
  constructor
  · rintro ⟨m, hm, hs⟩
    by_cases h : m ≤ 1
    · simp [h] at hs
    · simp only [h, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hs
      exact ⟨m, hm, h, hs⟩
  · rintro ⟨m, hm, h, hs⟩
    refine ⟨m, hm, ?_⟩
    simp only [h, ite_false, List.mem_cons, List.not_mem_nil, or_false]
    exact hs

/-- Split widths level by level from the node sizes `S` of the current level. -/
def levelSplitsFuel : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, m :: S =>
    ((m :: S).filter (fun m => 2 ≤ m)).map (fun m => (m / 2, m - m / 2)) ++
      levelSplitsFuel f (nextSizes (m :: S))

theorem mem_levelSplitsFuel (p : ℕ × ℕ) :
    ∀ (f : ℕ) (S : List ℕ), p ∈ levelSplitsFuel f S ↔ ∃ s ∈ S, p ∈ ctSplitWidthsFuel f s := by
  intro f
  induction f with
  | zero => intro S; simp [levelSplitsFuel, ctSplitWidthsFuel]
  | succ f ih =>
    intro S
    cases S with
    | nil => simp [levelSplitsFuel]
    | cons m S =>
      rw [levelSplitsFuel, List.mem_append, ih]
      generalize m :: S = T
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_nextSizes,
        ctSplitWidthsFuel]
      constructor
      · rintro (⟨s, ⟨hs, h2⟩, rfl⟩ | ⟨s', ⟨s, hs, h1, hs'⟩, hp⟩)
        · refine ⟨s, hs, ?_⟩
          simp only [show ¬ s ≤ 1 by omega, ite_false, List.mem_cons, true_or]
        · refine ⟨s, hs, ?_⟩
          simp only [h1, ite_false, List.mem_cons, List.mem_append]
          rcases hs' with rfl | rfl
          · exact Or.inr (Or.inr hp)
          · exact Or.inr (Or.inl hp)
      · rintro ⟨s, hs, hp⟩
        by_cases h1 : s ≤ 1
        · simp [h1] at hp
        · simp only [h1, ite_false, List.mem_cons, List.mem_append] at hp
          rcases hp with rfl | hp | hp
          · exact Or.inl ⟨s, ⟨hs, by omega⟩, rfl⟩
          · exact Or.inr ⟨s - s / 2, ⟨s, hs, h1, Or.inr rfl⟩, hp⟩
          · exact Or.inr ⟨s / 2, ⟨s, hs, h1, Or.inl rfl⟩, hp⟩

/-- `ctSplitWidths n` level by level: at most two sizes per level, so `O(log n)` pairs. -/
def ctSplitWidthsFast (n : ℕ) : List (ℕ × ℕ) := levelSplitsFuel n [n]

theorem mem_ctSplitWidthsFast {n : ℕ} {p : ℕ × ℕ} :
    p ∈ ctSplitWidthsFast n ↔ p ∈ ctSplitWidths n := by
  simp [ctSplitWidthsFast, ctSplitWidths, mem_levelSplitsFuel]

/-- Operand widths of every root and middle call of the core, for data width `d`, work width `w`
and 2-adic valuation `v` of `N`, deduplicated: root R1 `(d,w)`, root R2 `(w,d+1)`, root R5 `(d+1,w)`;
P3 `(1,d+1)`; P4a/b `(w-v,d+1)`; P4c `(v,d+1)` iff `v ≠ 0`; the CT families on `w` (C1/C5),
`d+1` (C2/C3b/C4a), `d+2` (C3a) and `w-v` (C4b/c). -/
def coreSiteWidths (d w v : ℕ) : List (ℕ × ℕ) :=
  dedupInto []
    ([(d, w), (w, d + 1), (d + 1, w), (1, d + 1), (w - v, d + 1)] ++
      (if v = 0 then [] else [(v, d + 1)]) ++
      ctSplitWidthsFast w ++ ctSplitWidthsFast (d + 1) ++ ctSplitWidthsFast (d + 2) ++
      ctSplitWidthsFast (w - v))

/-! ## Widths of the core's registers -/

section Sizes
variable (ctx : ArithmeticContext)

theorem regSize_dataCarry : regSize (dataCarry ctx) = ctx.data.width + 1 := by
  change (dataCarry ctx).qubits.length = ctx.data.active.qubits.length + 1
  rw [dataCarry_qubits]
  simp

theorem step3Helper_mem_work (hw : 0 < ctx.work.width) :
    step3Helper ctx ∈ ctx.work.active.qubits := by
  unfold step3Helper
  rw [getElem!_pos ctx.work.active.qubits 0 hw]
  exact List.getElem_mem hw

theorem wideOf_qubits (hw : 0 < ctx.work.width) :
    (wideOf ctx).qubits = (dataCarry ctx).qubits ++ [step3Helper ctx] := by
  have hnd : ((dataCarry ctx).qubits ++ [step3Helper ctx]).Nodup := by
    refine List.Nodup.append (dataCarry ctx).nodup (List.nodup_singleton _) ?_
    rw [List.disjoint_singleton]
    intro h
    have ho : step3Helper ctx ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact ctx.hworkspace.2.2 ho (List.mem_append_left _ (step3Helper_mem_work ctx hw))
  simp only [wideOf, mkReg, hnd, dite_true]

theorem regSize_wideOf (hw : 0 < ctx.work.width) : regSize (wideOf ctx) = ctx.data.width + 2 := by
  have h := regSize_dataCarry ctx
  change (wideOf ctx).qubits.length = ctx.data.width + 2
  change (dataCarry ctx).qubits.length = ctx.data.width + 1 at h
  rw [wideOf_qubits ctx hw, List.length_append, h]
  rfl

theorem regSize_accum : regSize (coreLayout ctx).accum = ctx.data.width + 1 := by
  change ((coreLayout ctx).accum).qubits.length = ctx.data.active.qubits.length + 1
  rw [Layout.accum_qubits]
  simp [coreLayout]

theorem regSize_lowWork : regSize (coreLayout ctx).lowWork = ctx.work.width - valuation ctx := by
  change (ctx.work.active.qubits.take (splitIndex ctx)).length = ctx.work.active.qubits.length - _
  simp only [List.length_take, splitIndex]
  have e : ctx.work.width = ctx.work.active.qubits.length := rfl
  omega

theorem regSize_highWork (hv : valuation ctx ≤ ctx.work.width) :
    regSize (coreLayout ctx).highWork = valuation ctx := by
  change (ctx.work.active.qubits.drop (splitIndex ctx)).length = _
  change valuation ctx ≤ ctx.work.active.qubits.length at hv
  simp only [List.length_drop, splitIndex]
  have e : ctx.work.width = ctx.work.active.qubits.length := rfl
  omega

theorem valuation_eq_zero_of_odd (h : ctx.N % 2 = 1) : valuation ctx = 0 := by
  unfold valuation
  cases ctx.data.width with
  | zero => rfl
  | succ n => simp [valuationFuel, h, show ctx.N ≠ 0 by omega]

end Sizes

/-- **The width list is exact**: its members are precisely the operand widths of the core's
policy sites. -/
theorem mem_coreSiteWidths {ctx : ArithmeticContext} (hw : 0 < ctx.work.width)
    (hv : valuation ctx ≤ ctx.work.width) {p : ℕ × ℕ} :
    p ∈ coreSiteWidths ctx.data.width ctx.work.width (valuation ctx) ↔
      p ∈ (coreSites ctx).map siteWidth := by
  have hhigh : ((if regSize (coreLayout ctx).highWork = 0 then []
      else [((coreLayout ctx).highWork, (coreLayout ctx).accum)]) : Sites).map siteWidth =
      if valuation ctx = 0 then [] else [(valuation ctx, ctx.data.width + 1)] := by
    rw [regSize_highWork ctx hv]
    split_ifs <;> simp [siteWidth, regSize_highWork ctx hv, regSize_accum]
  have e1 : regSize ctx.data.active = ctx.data.width := rfl
  have e2 : regSize ctx.work.active = ctx.work.width := rfl
  have e3 : regSize (qubitReg ctx.flag) = 1 := rfl
  simp only [coreSites, rootSites, coreCalls, step3Sites, translationSites, streamSites,
    List.map_append, List.map_cons, List.map_nil, hhigh, ctSplits_map_siteWidth, siteWidth,
    regSize_dataCarry, regSize_wideOf ctx hw, regSize_accum, regSize_lowWork, e1, e2, e3]
  simp only [coreSiteWidths, mem_dedupInto, List.not_mem_nil, false_or, List.mem_append,
    mem_ctSplitWidthsFast, List.mem_cons, or_false]
  tauto

/-! ## Disjointness is automatic under `CorePools` -/

/-- The live operand bits of the core: data, work, the carry bit, both helpers and the flag. -/
def coreLive (ctx : ArithmeticContext) : List ℕ :=
  ctx.data.active.qubits ++ ctx.work.active.qubits ++
    [dataTop ctx, step4Helper ctx, step3Helper ctx, ctx.flag]

/-- A site whose operands are disjoint and made of live bits. -/
def LiveSite (ctx : ArithmeticContext) (p : Reg × Reg) : Prop :=
  Shor.Disjoint p.1 p.2 ∧ (∀ q ∈ p.1.qubits, q ∈ coreLive ctx) ∧ (∀ q ∈ p.2.qubits, q ∈ coreLive ctx)

theorem ctSplitsFuel_sub (f : ℕ) (r : Reg) :
    ∀ p ∈ ctSplitsFuel f r, Shor.Disjoint p.1 p.2 ∧ (∀ q ∈ p.1.qubits, q ∈ r.qubits) ∧
      (∀ q ∈ p.2.qubits, q ∈ r.qubits) := by
  induction f generalizing r with
  | zero => intro p hp; simp [ctSplitsFuel] at hp
  | succ f ih =>
    intro p hp
    by_cases h : regSize r ≤ 1
    · simp [ctSplitsFuel, h] at hp
    simp only [ctSplitsFuel, h, ite_false, List.mem_cons, List.mem_append] at hp
    have hL : ∀ q ∈ (leftReg r).qubits, q ∈ r.qubits := fun q hq => List.mem_of_mem_take hq
    have hR : ∀ q ∈ (rightReg r).qubits, q ∈ r.qubits := fun q hq => List.mem_of_mem_drop hq
    rcases hp with rfl | hp | hp
    · exact ⟨List.disjoint_take_drop r.nodup le_rfl, hL, hR⟩
    · obtain ⟨h1, h2, h3⟩ := ih (rightReg r) p hp
      exact ⟨h1, fun q hq => hR q (h2 q hq), fun q hq => hR q (h3 q hq)⟩
    · obtain ⟨h1, h2, h3⟩ := ih (leftReg r) p hp
      exact ⟨h1, fun q hq => hL q (h2 q hq), fun q hq => hL q (h3 q hq)⟩

theorem ctSplits_sub (r : Reg) :
    ∀ p ∈ ctSplits r, Shor.Disjoint p.1 p.2 ∧ (∀ q ∈ p.1.qubits, q ∈ r.qubits) ∧
      (∀ q ∈ p.2.qubits, q ∈ r.qubits) :=
  ctSplitsFuel_sub _ r

section Live
variable {ctx : ArithmeticContext}

private theorem live_data {q : ℕ} (h : q ∈ ctx.data.active.qubits) : q ∈ coreLive ctx := by
  simp [coreLive, h]

private theorem live_work {q : ℕ} (h : q ∈ ctx.work.active.qubits) : q ∈ coreLive ctx := by
  simp [coreLive, h]

private theorem live_dataCarry {q : ℕ} (h : q ∈ (dataCarry ctx).qubits) : q ∈ coreLive ctx := by
  rw [dataCarry_qubits] at h
  rcases List.mem_append.mp h with h | h
  · exact live_data h
  · simp [coreLive, List.mem_singleton.mp h]

private theorem live_wideOf {q : ℕ} (h : q ∈ (wideOf ctx).qubits) : q ∈ coreLive ctx := by
  unfold wideOf mkReg at h
  split_ifs at h
  · rcases List.mem_append.mp h with h | h
    · exact live_dataCarry h
    · simp [coreLive, List.mem_singleton.mp h]
  · simp [Reg.empty] at h

private theorem live_accum {q : ℕ} (h : q ∈ (coreLayout ctx).accum.qubits) : q ∈ coreLive ctx := by
  rw [Layout.accum_qubits] at h
  rcases List.mem_append.mp h with h | h
  · exact live_data h
  · simp [coreLive, List.mem_singleton.mp h, coreLayout]

private theorem live_lowWork {q : ℕ} (h : q ∈ (coreLayout ctx).lowWork.qubits) :
    q ∈ coreLive ctx :=
  live_work (List.mem_of_mem_take h)

private theorem live_highWork {q : ℕ} (h : q ∈ (coreLayout ctx).highWork.qubits) :
    q ∈ coreLive ctx :=
  live_work (List.mem_of_mem_drop h)

private theorem liveSite_ct {r : Reg} (hr : ∀ q ∈ r.qubits, q ∈ coreLive ctx) :
    ∀ p ∈ ctSplits r, LiveSite ctx p := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := ctSplits_sub r p hp
  exact ⟨h1, fun q hq => hr q (h2 q hq), fun q hq => hr q (h3 q hq)⟩

private theorem dataCarry_work_disjoint : Shor.Disjoint (dataCarry ctx) ctx.work.active := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hw
  have ho : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ hq
  rw [Gate.ExtReg.ownedQubits_grow] at ho
  exact ctx.hworkspace.2.2 ho (List.mem_append_left _ hw)

/-- Every policy site of the core is a live site. -/
theorem coreSites_live : ∀ p ∈ coreSites ctx, LiveSite ctx p := by
  intro p hp
  simp only [coreSites, rootSites, coreCalls, step3Sites, translationSites, streamSites,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · subst hp
    refine ⟨?_, fun q hq => live_data hq, fun q hq => live_work hq⟩
    rw [Shor.Disjoint, List.disjoint_left]
    intro q hd hw
    exact ctx.hworkspace.2.2 (List.mem_append_left _ hd) (List.mem_append_left _ hw)
  · subst hp
    exact ⟨List.Disjoint.symm dataCarry_work_disjoint, fun q hq => live_work hq,
      fun q hq => live_dataCarry hq⟩
  · subst hp
    exact ⟨dataCarry_work_disjoint, fun q hq => live_dataCarry hq, fun q hq => live_work hq⟩
  · exact liveSite_ct (fun q hq => live_work hq) p hp
  · exact liveSite_ct (fun q hq => live_dataCarry hq) p hp
  · exact liveSite_ct (fun q hq => live_wideOf hq) p hp
  · exact liveSite_ct (fun q hq => live_dataCarry hq) p hp
  · subst hp
    have hf : ctx.flag ∉ (dataCarry ctx).qubits := by
      rw [dataCarry_qubits]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(coreLayout ctx).flag_not_data, (coreLayout ctx).flag_ne_top⟩
    refine ⟨?_, ?_, fun q hq => live_dataCarry hq⟩
    · rw [Shor.Disjoint, List.disjoint_left]
      intro q hq hd
      simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
      exact hf (hq ▸ hd)
    · intro q hq
      simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
      simp [coreLive, hq]
  · exact liveSite_ct (fun q hq => live_accum hq) p hp
  · subst hp
    exact ⟨(coreLayout ctx).low_accum, fun q hq => live_lowWork hq, fun q hq => live_accum hq⟩
  · exact liveSite_ct (fun q hq => live_lowWork hq) p hp
  · split_ifs at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨(coreLayout ctx).high_accum, fun q hq => live_highWork hq, fun q hq => live_accum hq⟩
  · exact liveSite_ct (fun q hq => live_work hq) p hp

end Live

/-- No pool qubit is a live operand bit. -/
theorem CorePools.not_live {ctx : ArithmeticContext} {pl : PolicyPools} (hpl : CorePools ctx pl) :
    ∀ q ∈ coreLive ctx, q ∉ pl.X.qubits ∧ q ∉ pl.Z.qubits := by
  intro q hq
  have key : q ∉ pl.X.qubits ++ pl.Z.qubits := by
    intro hp
    obtain ⟨h1, h2, h3, h4, _, h6, h7⟩ := hpl.2.2 q hp
    simp only [coreLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | hq | hq | hq | hq
    · exact h6 hq
    · exact h7 hq
    · exact h1 hq
    · exact h2 hq
    · exact h3 hq
    · exact h4 hq
  exact ⟨fun h => key (List.mem_append_left _ h), fun h => key (List.mem_append_right _ h)⟩

/-! ## Width-only fit -/

/-- Pools of sizes `nx`, `nz` hold the sign bit and `L.need` at the grown widths
`(a+1, b+1)` of every listed operand-width pair `(a, b)`: the capacity clauses of `PoolFit`. -/
def WidthFit (L : PhaseProductLowerer) (S : List (ℕ × ℕ)) (nx nz : ℕ) : Prop :=
  ∀ p ∈ S, 1 + (L.need (p.1 + 1) (p.2 + 1)).1 ≤ nx ∧
    1 + (L.need (p.1 + 1) (p.2 + 1)).2 ≤ nz

instance WidthFit.decidable (L : PhaseProductLowerer) (S : List (ℕ × ℕ)) (nx nz : ℕ) :
    Decidable (WidthFit L S nx nz) := by
  unfold WidthFit
  infer_instance

theorem WidthFit.mono {L : PhaseProductLowerer} {S : List (ℕ × ℕ)} {nx nz nx' nz' : ℕ}
    (h : WidthFit L S nx nz) (hx : nx ≤ nx') (hz : nz ≤ nz') : WidthFit L S nx' nz' :=
  fun p hp => ⟨(h p hp).1.trans hx, (h p hp).2.trans hz⟩

/-- On a live site, `PoolFit` is its capacity clauses. -/
theorem poolFit_iff_of_live {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
    (hpl : CorePools ctx pl) {p : Reg × Reg} (hp : LiveSite ctx p) :
    PoolFit L pl p.1 p.2 ↔
      1 + (L.need ((siteWidth p).1 + 1) ((siteWidth p).2 + 1)).1 ≤ regSize pl.X ∧
      1 + (L.need ((siteWidth p).1 + 1) ((siteWidth p).2 + 1)).2 ≤ regSize pl.Z := by
  obtain ⟨hxz, hx, hz⟩ := hp
  have away : ∀ (r : Reg), (∀ q ∈ r.qubits, q ∈ coreLive ctx) →
      Shor.Disjoint r pl.X ∧ Shor.Disjoint r pl.Z := fun r hr =>
    ⟨List.disjoint_left.mpr fun q hq => (hpl.not_live q (hr q hq)).1,
      List.disjoint_left.mpr fun q hq => (hpl.not_live q (hr q hq)).2⟩
  obtain ⟨h1, h2⟩ := away p.1 hx
  obtain ⟨h3, h4⟩ := away p.2 hz
  unfold PoolFit
  simp only [siteWidth]
  exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hxz, h1, h2, h3, h4, h⟩⟩

/-- **Lemma 14 (exact core).** Under `CorePools`, the site fit of the core is the width-only fit
on `coreSiteWidths d w v` with `d = data.width`, `w = work.width`, `v = valuation ctx`. -/
theorem coreSitesFit_iff_widthFit {L : PhaseProductLowerer} {ctx : ArithmeticContext}
    {pl : PolicyPools} (hpl : CorePools ctx pl) (hw : 0 < ctx.work.width)
    (hv : valuation ctx ≤ ctx.work.width) :
    CoreSitesFit L ctx pl ↔
      WidthFit L (coreSiteWidths ctx.data.width ctx.work.width (valuation ctx))
        (regSize pl.X) (regSize pl.Z) := by
  unfold CoreSitesFit WidthFit
  constructor
  · intro h p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((mem_coreSiteWidths hw hv).mp hp)
    exact (poolFit_iff_of_live hpl (coreSites_live s hs)).mp (h s hs)
  · intro h s hs
    exact (poolFit_iff_of_live hpl (coreSites_live s hs)).mpr
      (h _ ((mem_coreSiteWidths hw hv).mpr (List.mem_map_of_mem hs)))

/-! ## Approximate-CT retained terms -/

/-- Widths of the high-bit view `highReg r t` of a register of width `a`. -/
def truncWidth (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - (p.1 - t), p.2 - (p.2 - t))

theorem regSize_highReg (r : Reg) (t : ℕ) : regSize (highReg r t) = regSize r - (regSize r - t) := by
  change (r.qubits.drop (r.width - t)).length = r.qubits.length - (r.qubits.length - t)
  simp [Reg.width]

/-- Operand widths of the approximate core's retained terms (cutoffs `t1`, `t2`, `t5`). -/
def approxSiteWidths (d w t1 t2 t5 : ℕ) : List (ℕ × ℕ) :=
  dedupInto []
    ((ctSplitWidthsFast w).map (truncWidth t1) ++ (ctSplitWidthsFast (d + 1)).map (truncWidth t2) ++
      (ctSplitWidthsFast w).map (truncWidth t5))

theorem approxSplits_map_siteWidth (t : ℕ) (r : Reg) :
    (approxSplits t r).map siteWidth = (ctSplitWidths (regSize r)).map (truncWidth t) := by
  rw [← ctSplits_map_siteWidth, approxSplits, List.map_map, List.map_map]
  congr 1
  funext p
  simp [siteWidth, truncWidth, regSize_highReg]

theorem mem_approxSiteWidths {ctx : ArithmeticContext} {t1 t2 t5 : ℕ} {p : ℕ × ℕ} :
    p ∈ approxSiteWidths ctx.data.width ctx.work.width t1 t2 t5 ↔
      p ∈ (approxRetainedSites ctx t1 t2 t5).map siteWidth := by
  simp only [approxRetainedSites, List.map_append, approxSplits_map_siteWidth, regSize_dataCarry]
  simp only [approxSiteWidths, mem_dedupInto, List.not_mem_nil, false_or, List.mem_append,
    List.mem_map, mem_ctSplitWidthsFast]
  rfl

theorem approxRetainedSites_live {ctx : ArithmeticContext} {t1 t2 t5 : ℕ} :
    ∀ p ∈ approxRetainedSites ctx t1 t2 t5, LiveSite ctx p := by
  have ht : ∀ (t : ℕ) (r : Reg), (∀ q ∈ r.qubits, q ∈ coreLive ctx) →
      ∀ p ∈ approxSplits t r, LiveSite ctx p := by
    intro t r hr p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2, h3⟩ := ctSplits_sub r s hs
    have e1 : ∀ q ∈ (highReg s.1 t).qubits, q ∈ s.1.qubits := fun q hq => List.mem_of_mem_drop hq
    have e2 : ∀ q ∈ (highReg s.2 t).qubits, q ∈ s.2.qubits := fun q hq => List.mem_of_mem_drop hq
    refine ⟨?_, fun q hq => hr q (h2 q (e1 q hq)), fun q hq => hr q (h3 q (e2 q hq))⟩
    rw [Shor.Disjoint, List.disjoint_left]
    exact fun _ ha hb => h1 (e1 _ ha) (e2 _ hb)
  intro p hp
  simp only [approxRetainedSites, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact ht t1 _ (fun q hq => by simp [coreLive, hq]) p hp
  · exact ht t2 _ (fun q hq => by
      rw [dataCarry_qubits] at hq
      rcases List.mem_append.mp hq with hq | hq
      · simp [coreLive, hq]
      · simp [coreLive, List.mem_singleton.mp hq]) p hp
  · exact ht t5 _ (fun q hq => by simp [coreLive, hq]) p hp

/-- **Lemma 14 (approximate retained terms).** Under `CorePools`, `ApproxSitesFit` is the
width-only fit on `approxSiteWidths d w t1 t2 t5`. -/
theorem approxSitesFit_iff_widthFit {L : PhaseProductLowerer} {ctx : ArithmeticContext}
    {pl : PolicyPools} (hpl : CorePools ctx pl) (t1 t2 t5 : ℕ) :
    ApproxSitesFit L ctx pl t1 t2 t5 ↔
      WidthFit L (approxSiteWidths ctx.data.width ctx.work.width t1 t2 t5)
        (regSize pl.X) (regSize pl.Z) := by
  unfold ApproxSitesFit WidthFit
  constructor
  · intro h p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (mem_approxSiteWidths.mp hp)
    exact (poolFit_iff_of_live hpl (approxRetainedSites_live s hs)).mp (h s hs)
  · intro h s hs
    exact (poolFit_iff_of_live hpl (approxRetainedSites_live s hs)).mpr
      (h _ (mem_approxSiteWidths.mpr (List.mem_map_of_mem hs)))

/-! ## Minimal pool sizes, kernel-computable -/

/-- The least pool sizes `(nx, nz)` for which every listed pair fits, for a reserve model `res`
(evaluated once per pair). -/
def poolNeedOf (res : ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: S =>
    match res (p.1 + 1) (p.2 + 1), poolNeedOf res S with
    | (a, b), (c, e) => (max (1 + a) c, max (1 + b) e)

/-- `poolNeedOf` for the policy's reserve model. -/
def poolNeed (L : PhaseProductLowerer) (S : List (ℕ × ℕ)) : ℕ × ℕ :=
  poolNeedOf (L.need) S

theorem poolNeedOf_cons (res : ℕ → ℕ → ℕ × ℕ) (p : ℕ × ℕ) (S : List (ℕ × ℕ)) :
    poolNeedOf res (p :: S) =
      (max (1 + (res (p.1 + 1) (p.2 + 1)).1) (poolNeedOf res S).1,
        max (1 + (res (p.1 + 1) (p.2 + 1)).2) (poolNeedOf res S).2) := by
  rw [poolNeedOf]

/-- `WidthFit` is two comparisons against the least pool sizes. -/
theorem widthFit_iff_poolNeed (L : PhaseProductLowerer) (S : List (ℕ × ℕ)) (nx nz : ℕ) :
    WidthFit L S nx nz ↔ (poolNeed L S).1 ≤ nx ∧ (poolNeed L S).2 ≤ nz := by
  unfold WidthFit poolNeed
  induction S with
  | nil => simp [poolNeedOf]
  | cons p S ih =>
    rw [poolNeedOf_cons, List.forall_mem_cons, ih]
    simp only [max_le_iff]
    tauto

/-- `poolNeed` by ForShor's fuel recursion for the reserve (`reserveBudgetD_eq`), which the
kernel evaluates. -/
theorem poolNeed_eq_budget (P : ShorLoweringPolicy) (S : List (ℕ × ℕ)) :
    poolNeed (PhaseProductLowerer.ofPolicy P) S =
      poolNeedOf (reserveBudgetD P.widthRule (Policy.compile P)) S := by
  show poolNeedOf (Policy.reserveNeed P) S = _
  rw [QubitCount.reserveBudgetD_eq]

/-! ## Canonical pools -/

section Canonical
variable (ctx : ArithmeticContext)

private theorem mem_data_reserve {q : ℕ} {nx : ℕ}
    (h : q ∈ ((ctx.data.reserve.drop 1).take nx).qubits) : q ∈ ctx.data.reserve.qubits.drop 1 :=
  List.mem_of_mem_take h

private theorem mem_work_reserve {q : ℕ} {nz : ℕ}
    (h : q ∈ ((ctx.work.reserve.drop 1).take nz).qubits) : q ∈ ctx.work.reserve.qubits.drop 1 :=
  List.mem_of_mem_take h

/-- The canonical pools: the first `nx` bits of `data.reserve.drop 1` and the first `nz` bits
of `work.reserve.drop 1`. -/
def canonicalPools (nx nz : ℕ) : PolicyPools where
  X := (ctx.data.reserve.drop 1).take nx
  Z := (ctx.work.reserve.drop 1).take nz
  disjoint := by
    rw [Shor.Disjoint, List.disjoint_left]
    intro q hx hz
    exact ctx.hworkspace.2.2 (List.mem_append_right _ (List.mem_of_mem_drop (mem_data_reserve ctx hx)))
      (List.mem_append_right _ (List.mem_of_mem_drop (mem_work_reserve ctx hz)))

theorem regSize_canonicalPools_X {nx nz : ℕ} (h : nx + 1 ≤ ctx.data.capacity) :
    regSize (canonicalPools ctx nx nz).X = nx := by
  change (((ctx.data.reserve.qubits).drop 1).take nx).length = nx
  change nx + 1 ≤ ctx.data.reserve.qubits.length at h
  simp only [List.length_take, List.length_drop]
  omega

theorem regSize_canonicalPools_Z {nx nz : ℕ} (h : nz + 1 ≤ ctx.work.capacity) :
    regSize (canonicalPools ctx nx nz).Z = nz := by
  change (((ctx.work.reserve.qubits).drop 1).take nz).length = nz
  change nz + 1 ≤ ctx.work.reserve.qubits.length at h
  simp only [List.length_take, List.length_drop]
  omega

private theorem head_not_mem_drop (l : List ℕ) (hl : l.Nodup) {q : ℕ} (hq : q ∈ l.drop 1) :
    q ≠ l[0]! := by
  cases l with
  | nil => simp at hq
  | cons a t =>
    simp only [List.drop_succ_cons, List.drop_zero] at hq
    intro he
    simp only [he, List.getElem!_cons_zero] at hq
    exact (List.nodup_cons.mp hl).1 hq

/-- **`CorePools` for the canonical pools**, structurally (no per-qubit check): the prefixes of
`data.reserve.drop 1` and `work.reserve.drop 1` avoid every live bit and the control. -/
theorem canonicalPools_corePools (iso : FullControlIsolated ctx) (hw : 0 < ctx.work.width)
    (nx nz : ℕ) : CorePools ctx (canonicalPools ctx nx nz) := by
  have hdis := ctx.hworkspace.2.2
  have hflagD : ctx.flag ∉ ctx.data.ownedQubits := by
    have h := ctx.hstep4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at h
  have hflagW := ctx.hstep4.flag_not_work
  have h3 := step3Helper_mem_work ctx hw
  have h4 := step4Helper_mem ctx
  have hd := dataTop_mem ctx
  refine ⟨fun q hq => mem_data_reserve ctx hq, fun q hq => mem_work_reserve ctx hq, ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have hr := mem_data_reserve ctx hq
    have hR : q ∈ ctx.data.reserve.qubits := List.mem_of_mem_drop hr
    have hO : q ∈ ctx.data.ownedQubits := List.mem_append_right _ hR
    refine ⟨head_not_mem_drop _ ctx.data.reserve.nodup hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; exact hdis hO (List.mem_append_right _ (he ▸ h4))
    · intro he; exact hdis hO (List.mem_append_left _ (he ▸ h3))
    · intro he; exact hflagD (he ▸ hO)
    · intro he; exact iso.1 (he ▸ hO)
    · intro ha; exact ctx.data.active_reserve_disjoint ha hR
    · intro ha; exact hdis hO (List.mem_append_left _ ha)
  · have hr := mem_work_reserve ctx hq
    have hR : q ∈ ctx.work.reserve.qubits := List.mem_of_mem_drop hr
    have hO : q ∈ ctx.work.ownedQubits := List.mem_append_right _ hR
    refine ⟨?_, head_not_mem_drop _ ctx.work.reserve.nodup hr, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; exact hdis (List.mem_append_right _ (he ▸ hd)) hO
    · intro he; exact ctx.work.active_reserve_disjoint (he ▸ h3) hR
    · intro he; exact hflagW (he ▸ hO)
    · intro he; exact iso.2.1 (he ▸ hO)
    · intro ha; exact hdis (List.mem_append_left _ ha) hO
    · intro ha; exact ctx.work.active_reserve_disjoint ha hR

/-- **Width-only fit on the canonical pools.** If the reserves have room for the sign bit plus
`nx` (data side) and `nz` (work side) bits, a width-only fit at `(nx, nz)` gives `CorePools` and
`CoreSitesFit` for the canonical pools. -/
theorem canonicalPools_coreSitesFit {L : PhaseProductLowerer} (iso : FullControlIsolated ctx)
    (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width) {nx nz : ℕ}
    (hx : nx + 1 ≤ ctx.data.capacity) (hz : nz + 1 ≤ ctx.work.capacity)
    (hfit : WidthFit L (coreSiteWidths ctx.data.width ctx.work.width (valuation ctx)) nx nz) :
    CorePools ctx (canonicalPools ctx nx nz) ∧ CoreSitesFit L ctx (canonicalPools ctx nx nz) := by
  have hpl := canonicalPools_corePools ctx iso hw nx nz
  refine ⟨hpl, (coreSitesFit_iff_widthFit hpl hw hv).mpr ?_⟩
  rw [regSize_canonicalPools_X ctx hx, regSize_canonicalPools_Z ctx hz]
  exact hfit

end Canonical

#print axioms ctSplits_map_siteWidth
#print axioms mem_ctSplitWidthsFast
#print axioms mem_coreSiteWidths
#print axioms coreSites_live
#print axioms coreSitesFit_iff_widthFit
#print axioms approxSitesFit_iff_widthFit
#print axioms widthFit_iff_poolNeed
#print axioms poolNeed_eq_budget
#print axioms canonicalPools_corePools
#print axioms canonicalPools_coreSitesFit

end Hybrid
