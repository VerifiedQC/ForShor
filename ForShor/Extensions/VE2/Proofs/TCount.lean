/-
Provenance (VE-P17 promotion). `sf_runs/VE-P17/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2d`
at 583ae4898; check-final PASS 5/5, every target kernel-checked, standard axioms; sf-judge and both reference
judges faithful; transcript clean). Claims: C1 T-certificate soundness, C2 the selected31 594-node T DAG is certified, C3 phase-site T, C4 window/readout/catalyst T, C5 run T = 7,949,344,108 (IF's published T count for (e), under IF's convention, from IF's DAG data). Verbatim except: reference-name aliases in `Shor.VE2.Reference`
(`packages/VE-P17/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks appended.
Reported options: `set_option maxRecDepth 1000000` (two sections; C2 by chunked `decide +kernel`, no
`native_decide`). **Data-level only**: the DAG is IF's; tying it to our lowered circuit (Q1 T walk) is pending (D7).
-/
import ForShor.Extensions.VE2.TCountData

namespace Shor.VE2.TCount
section N1

theorem sf_C1 : TCertSoundClaim := by
  intro d T ⟨hlen, hchk⟩ i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi
  have hiT : i < T.length := hlen ▸ hi
  have hc := hchk i hi
  have hlt : (T.take i).length = i := by simp; omega
  have hIH : ∀ j, j < i → (T.take i)[j]? = tcount d j := by
    intro j hj
    rw [List.getElem?_take_of_lt hj]
    exact (ih j hj (by omega)).symm
  unfold tCheckAt at hc
  rw [tcount]
  cases hd : d[i]? with
  | none => rw [hd] at hc; simp at hc
  | some n =>
    rw [hd] at hc
    simp only [beq_iff_eq] at hc
    cases n with
    | leaf a => simpa [tNode] using hc
    | body own calls =>
      simp only [tNode] at hc
      have : (calls.map fun c => if _h : c.1 < i then (tcount d c.1).map (c.2 * ·) else none)
          = calls.map fun c => if c.1 < (T.take i).length then (T.take i)[c.1]?.map (c.2 * ·) else none := by
        apply List.map_congr_left
        intro c _
        rw [hlt]
        by_cases h : c.1 < i
        · simp [h, hIH c.1 h]
        · simp [h]
      dsimp only
      rw [this]
      exact hc

end N1
section N2


set_option maxRecDepth 1000000

theorem sf_len : tDag.length = tClaimed.length := by decide +kernel
theorem sf_ch0 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 0) = true := by decide +kernel
theorem sf_ch50 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 50) = true := by decide +kernel
theorem sf_ch100 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 100) = true := by decide +kernel
theorem sf_ch150 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 150) = true := by decide +kernel
theorem sf_ch200 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 200) = true := by decide +kernel
theorem sf_ch250 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 250) = true := by decide +kernel
theorem sf_ch300 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 300) = true := by decide +kernel
theorem sf_ch350 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 350) = true := by decide +kernel
theorem sf_ch400 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 400) = true := by decide +kernel
theorem sf_ch450 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 450) = true := by decide +kernel
theorem sf_ch500 : ∀ i, i < 50 → tCheckAt tDag tClaimed (i + 500) = true := by decide +kernel
theorem sf_ch550 : ∀ i, i < 44 → tCheckAt tDag tClaimed (i + 550) = true := by decide +kernel
theorem sf_C2 : TDagCertifiedClaim := by
  refine ⟨sf_len, ?_⟩
  intro i hi
  have hl : tDag.length = 594 := by decide +kernel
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
  else
    have := sf_ch550 (i - 550) (by omega)
    rwa [show i - 550 + 550 = i by omega] at this


end N2
section N3


set_option maxRecDepth 1000000

theorem sf_hl : tDag.length = 594 := by decide +kernel
theorem sf_g203 : tClaimed[203]? = some 18381624 := by decide +kernel
theorem sf_g380 : tClaimed[380]? = some 2635376 := by decide +kernel
theorem sf_g580 : tClaimed[580]? = some 18382260 := by decide +kernel
theorem sf_g591 : tClaimed[591]? = some 52495512 := by decide +kernel
theorem sf_g592 : tClaimed[592]? = some 50365592 := by decide +kernel
theorem sf_g593 : tClaimed[593]? = some 7949344108 := by decide +kernel
theorem sf_readout : readoutT 4096 26 wordT = 12119450 := by decide +kernel
theorem sf_cat : catalystPrepT 33 wordT = 3917 := by decide +kernel

theorem sf_at (h1 : TCertSoundClaim) (h2 : TDagCertifiedClaim) (i : ℕ) (hi : i < 594) :
    tcount tDag i = tClaimed[i]? := by
  apply h1 tDag tClaimed h2
  rw [sf_hl]; exact hi

theorem sf_C3_aux (h1 : TCertSoundClaim) (h2 : TDagCertifiedClaim) : SiteTClaim := by
  refine ⟨?_, ?_, ?_⟩
  · show tcount tDag 203 = _
    rw [sf_at h1 h2 203 (by decide)]; exact sf_g203
  · show tcount tDag 380 = _
    rw [sf_at h1 h2 380 (by decide)]; exact sf_g380
  · show tcount tDag 580 = _
    rw [sf_at h1 h2 580 (by decide)]; exact sf_g580

theorem sf_C4_aux (h1 : TCertSoundClaim) (h2 : TDagCertifiedClaim) : WindowTClaim := by
  refine ⟨?_, ?_, sf_readout, sf_cat⟩
  · show tcount tDag 591 = _
    rw [sf_at h1 h2 591 (by decide)]; exact sf_g591
  · show tcount tDag 592 = _
    rw [sf_at h1 h2 592 (by decide)]; exact sf_g592

theorem sf_C5_aux (h1 : TCertSoundClaim) (h2 : TDagCertifiedClaim) : RunTClaim := by
  show tcount tDag 593 = _
  rw [sf_at h1 h2 593 (by decide)]; exact sf_g593


end N3

theorem sf_C3 : SiteTClaim := sf_C3_aux sf_C1 sf_C2
theorem sf_C4 : WindowTClaim := sf_C4_aux sf_C1 sf_C2
theorem sf_C5 : RunTClaim := sf_C5_aux sf_C1 sf_C2

end Shor.VE2.TCount


namespace Shor.VE2.Reference
open Shor.VE2.TCount

/-- Reference-name alias (`packages/VE-P17/_judge/Reference.lean`). -/
theorem ve_p17_sound : TCertSoundClaim :=
  Shor.VE2.TCount.sf_C1

/-- Reference-name alias (`packages/VE-P17/_judge/Reference.lean`). -/
theorem ve_p17_certified : TDagCertifiedClaim :=
  Shor.VE2.TCount.sf_C2

/-- Reference-name alias (`packages/VE-P17/_judge/Reference.lean`). -/
theorem ve_p17_sites : SiteTClaim :=
  Shor.VE2.TCount.sf_C3

/-- Reference-name alias (`packages/VE-P17/_judge/Reference.lean`). -/
theorem ve_p17_windows : WindowTClaim :=
  Shor.VE2.TCount.sf_C4

/-- Reference-name alias (`packages/VE-P17/_judge/Reference.lean`). -/
theorem ve_p17_run : RunTClaim :=
  Shor.VE2.TCount.sf_C5

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p17_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p17_sound

/-- info: 'Shor.VE2.Reference.ve_p17_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p17_certified

/-- info: 'Shor.VE2.Reference.ve_p17_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p17_sites

/-- info: 'Shor.VE2.Reference.ve_p17_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p17_windows

/-- info: 'Shor.VE2.Reference.ve_p17_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p17_run
