import ForShor.Extensions.VE2.GuardSkip
import ForShor.Extensions.VE2.GuardRemap

namespace Shor.VE2.Native.GuardPadding

/-- The skipped block is deleted from both the log and its mask. A following
suffix can already include further skips. -/
theorem project {K : ℕ} {π : List Bool} {x : Record} (hx : x.length = K + π.length)
    (z t : Record) (τ : List Bool) :
    proj K (π ++ (List.replicate z.length true ++ τ)) (x ++ z ++ t) =
      proj K π x ++ keepMain τ t := by
  rw [List.append_assoc, proj_append hx, keepMain_append _ _ _ _ (List.length_replicate.symm),
      keepMain_replicate_true, List.nil_append]

/-- Pointwise equality of projected probabilities after any fixed continuation
branch. `F` sees the shortened local history; in particular the padded machine
does not use an obsolete absolute selector for any later operation. -/
theorem Matches.projected {qs : QSemantics} {n : ℕ} {on : Bool} {padded short : MState qs}
    (h : Matches n on padded short) {K : ℕ} {π : List Bool} {x : Record} (hx : x.length = K + π.length)
    (t : Record) (τ : List Bool) (y : Record) (F : Record → qs.State → qs.State) (hz : ∀ r, F r 0 = 0) :
    (∑ z : List.Vector Bool n,
      if proj K (π ++ (List.replicate n true ++ τ)) (x ++ z.1 ++ t) = y then
        ‖F (x ++ localLog on z.1) (padded z.1)‖ ^ 2 else 0) =
    ∑ z : List.Vector Bool (width on n),
      if proj K (π ++ (List.replicate (width on n) true ++ τ)) (x ++ z.1 ++ t) = y then
        ‖F (x ++ z.1) (short z.1)‖ ^ 2 else 0 := by
  have hp (m : ℕ) (z : List.Vector Bool m) :
      proj K (π ++ (List.replicate m true ++ τ)) (x ++ z.1 ++ t) = proj K π x ++ keepMain τ t := by
    simpa only [z.2] using project hx z.1 t τ
  simp only [hp]
  exact h.sum (fun r v => if proj K π x ++ keepMain τ t = y then ‖F (x ++ r) v‖ ^ 2 else 0)
    (fun r => by simp [hz])

/-- Actual U4 correction length and oldest-first selector list. This is an
order-preserving remapping, not a permutation of a synthesized gate list. -/
theorem oldest_first {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} (h : R.Linked S)
    {i j : ℕ} (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (x z t : Record) (hx : x.length = R.oFlag i + 1) (hz : z.length = R.u4B.numMeas) :
    let on := x.getD (R.oFlag i) false
    let k := R.offset i + j
    let ds := (List.range (min 25 k)).reverse
    ds.map (fun d => (Words.control (remap x.length z.length on ∘ R.slot) k d
      (x ++ localLog on z ++ t), d+2)) =
    ds.map (fun d => (Words.control R.slot k d (x ++ z ++ t), d+2)) := by
  dsimp only
  apply feedback
  intro d hd
  have hn : R.u4B.numMeas = 1437149 := Slots.correction_count h.shape
  rw [hx, hz, hn]
  exact safe_history h hi hj (List.mem_range.mp (List.mem_reverse.mp hd))

end Shor.VE2.Native.GuardPadding
