/-
Provenance (VE-P10 promotion). `sf_runs/VE-P10/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2b`
at 0bd8c06ab, $0.39; check-final PASS 5/5, every target kernel-checked, axioms [propext, Quot.sound]; sf-judge and
both reference judges faithful; transcript clean). Claims: C1 certificate soundness, C2a the selected31 DAG data is
certified (16 chunks of `decide +kernel`, ForShor precedent; no `native_decide`), C2 phase-site peaks, C3 tree
workspace 358,579, C4 run peak (6237, 6237, 887083) under IF's convention. Verbatim except: reference-name aliases in
`Shor.VE2.Reference` (`packages/VE-P10/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks appended.
Reported options: `set_option maxRecDepth 1000000` (file-level and per chunk).
-/
import ForShor.Extensions.VE2.TreePeakData
namespace Shor.VE2.TreePeak
theorem sf_C1 : Shor.VE2.TreePeak.CertifiedSoundClaim := by
  intro d T ⟨hlen, hchk⟩ i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi
  have hiT : i < T.length := hlen ▸ hi
  have hc := hchk i hi
  have hlt : (T.take i).length = i := by simp; omega
  have hIH : ∀ j, j < i → (T.take i)[j]? = summary d j := by
    intro j hj
    rw [List.getElem?_take_of_lt hj]
    exact (ih j hj (by omega)).symm
  unfold checkAt at hc
  rw [summary]
  cases hd : d[i]? with
  | none => rw [hd] at hc; simp at hc
  | some n =>
    rw [hd] at hc
    simp only [beq_iff_eq] at hc
    cases n with
    | leaf a b c => simpa [tableNode] using hc
    | body nin nout callees items =>
      simp only [tableNode] at hc
      have : (callees.map fun j => if _h : j < i then summary d j else none)
          = callees.map fun j => if j < (T.take i).length then (T.take i)[j]? else none := by
        apply List.map_congr_left
        intro j _
        rw [hlt]
        by_cases h : j < i
        · simp [h, hIH j h]
        · simp [h]
      dsimp only
      rw [this]
      exact hc
set_option maxRecDepth 1000000
theorem sf_len : runDag.length = claimedTable.length := by decide +kernel
theorem sf_ch0 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 0) = true := by decide +kernel
theorem sf_ch50 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 50) = true := by decide +kernel
theorem sf_ch100 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 100) = true := by decide +kernel
theorem sf_ch150 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 150) = true := by decide +kernel
theorem sf_ch200 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 200) = true := by decide +kernel
theorem sf_ch250 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 250) = true := by decide +kernel
theorem sf_ch300 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 300) = true := by decide +kernel
theorem sf_ch350 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 350) = true := by decide +kernel
theorem sf_ch400 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 400) = true := by decide +kernel
theorem sf_ch450 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 450) = true := by decide +kernel
theorem sf_ch500 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 500) = true := by decide +kernel
theorem sf_ch550 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 550) = true := by decide +kernel
theorem sf_ch600 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 600) = true := by decide +kernel
theorem sf_ch650 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 650) = true := by decide +kernel
theorem sf_ch700 : ∀ i, i < 50 → checkAt runDag claimedTable (i + 700) = true := by decide +kernel
theorem sf_ch750 : ∀ i, i < 24 → checkAt runDag claimedTable (i + 750) = true := by decide +kernel
theorem sf_C2a : RunDagCertifiedClaim := by
  refine ⟨sf_len, ?_⟩
  intro i hi
  have hl : runDag.length = 774 := by decide +kernel
  rw [hl] at hi
  if h0 : i < 50 then
    have := sf_ch0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  else if h1 : i < 100 then
    have := sf_ch50 (i - 50) (by omega)
    rwa [show i - 50 + 50 = i by omega] at this
  else if h2 : i < 150 then
    have := sf_ch100 (i - 100) (by omega)
    rwa [show i - 100 + 100 = i by omega] at this
  else if h3 : i < 200 then
    have := sf_ch150 (i - 150) (by omega)
    rwa [show i - 150 + 150 = i by omega] at this
  else if h4 : i < 250 then
    have := sf_ch200 (i - 200) (by omega)
    rwa [show i - 200 + 200 = i by omega] at this
  else if h5 : i < 300 then
    have := sf_ch250 (i - 250) (by omega)
    rwa [show i - 250 + 250 = i by omega] at this
  else if h6 : i < 350 then
    have := sf_ch300 (i - 300) (by omega)
    rwa [show i - 300 + 300 = i by omega] at this
  else if h7 : i < 400 then
    have := sf_ch350 (i - 350) (by omega)
    rwa [show i - 350 + 350 = i by omega] at this
  else if h8 : i < 450 then
    have := sf_ch400 (i - 400) (by omega)
    rwa [show i - 400 + 400 = i by omega] at this
  else if h9 : i < 500 then
    have := sf_ch450 (i - 450) (by omega)
    rwa [show i - 450 + 450 = i by omega] at this
  else if h10 : i < 550 then
    have := sf_ch500 (i - 500) (by omega)
    rwa [show i - 500 + 500 = i by omega] at this
  else if h11 : i < 600 then
    have := sf_ch550 (i - 550) (by omega)
    rwa [show i - 550 + 550 = i by omega] at this
  else if h12 : i < 650 then
    have := sf_ch600 (i - 600) (by omega)
    rwa [show i - 600 + 600 = i by omega] at this
  else if h13 : i < 700 then
    have := sf_ch650 (i - 650) (by omega)
    rwa [show i - 650 + 650 = i by omega] at this
  else if h14 : i < 750 then
    have := sf_ch700 (i - 700) (by omega)
    rwa [show i - 700 + 700 = i by omega] at this
  else
    have := sf_ch750 (i - 750) (by omega)
    rwa [show i - 750 + 750 = i by omega] at this
theorem sf_sum (i : ℕ) (hi : i < runDag.length) : summary runDag i = claimedTable[i]? :=
  sf_C1 runDag claimedTable sf_C2a i hi

set_option maxRecDepth 1000000 in
theorem sf_tab1 : claimedTable[u1Root]? = some ⟨6235, 6235, 364814⟩ := by decide +kernel
set_option maxRecDepth 1000000 in
theorem sf_tab2 : claimedTable[u2Root]? = some ⟨4188, 4188, 101074⟩ := by decide +kernel
set_option maxRecDepth 1000000 in
theorem sf_tab5 : claimedTable[u5Root]? = some ⟨6236, 6236, 364464⟩ := by decide +kernel
set_option maxRecDepth 1000000 in
theorem sf_tab4 : claimedTable[runRoot]? = some ⟨6237, 6237, 887083⟩ := by decide +kernel
set_option maxRecDepth 1000000 in
theorem sf_rlen : runDag.length = 774 := by decide +kernel

theorem sf_C2 : SitePeaksClaim := by
  have h : ∀ i, i < 774 → i < runDag.length := fun i hi => by rw [sf_rlen]; exact hi
  refine ⟨?_, ?_, ?_⟩
  · rw [sf_sum _ (h _ (by decide))]; exact sf_tab1
  · rw [sf_sum _ (h _ (by decide))]; exact sf_tab2
  · rw [sf_sum _ (h _ (by decide))]; exact sf_tab5

theorem sf_C3 : TreeWorkspaceClaim := by
  have h : ∀ i, i < 774 → i < runDag.length := fun i hi => by rw [sf_rlen]; exact hi
  obtain ⟨a, b, c⟩ := sf_C2
  exact ⟨_, _, _, a, b, c, by decide, by decide, by decide⟩

theorem sf_C4 : RunPeakClaim := by
  have h : ∀ i, i < 774 → i < runDag.length := fun i hi => by rw [sf_rlen]; exact hi
  unfold RunPeakClaim
  rw [sf_sum _ (h _ (by decide))]; exact sf_tab4
end Shor.VE2.TreePeak


namespace Shor.VE2.Reference
open Shor.VE2.TreePeak

/-- Reference-name alias (`packages/VE-P10/_judge/Reference.lean`). -/
theorem ve_p10_sound : CertifiedSoundClaim :=
  Shor.VE2.TreePeak.sf_C1

/-- Reference-name alias (`packages/VE-P10/_judge/Reference.lean`). -/
theorem ve_p10_certified : RunDagCertifiedClaim :=
  Shor.VE2.TreePeak.sf_C2a

/-- Reference-name alias (`packages/VE-P10/_judge/Reference.lean`). -/
theorem ve_p10_sites : SitePeaksClaim :=
  Shor.VE2.TreePeak.sf_C2

/-- Reference-name alias (`packages/VE-P10/_judge/Reference.lean`). -/
theorem ve_p10_workspace : TreeWorkspaceClaim :=
  Shor.VE2.TreePeak.sf_C3

/-- Reference-name alias (`packages/VE-P10/_judge/Reference.lean`). -/
theorem ve_p10_run : RunPeakClaim :=
  Shor.VE2.TreePeak.sf_C4

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p10_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p10_sound

/-- info: 'Shor.VE2.Reference.ve_p10_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p10_certified

/-- info: 'Shor.VE2.Reference.ve_p10_sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p10_sites

/-- info: 'Shor.VE2.Reference.ve_p10_workspace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p10_workspace

/-- info: 'Shor.VE2.Reference.ve_p10_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p10_run
