import ForShor.Extensions.VE2.Windowed.VisitForward
import ForShor.Extensions.VE2.Windowed.VisitTrip
import ForShor.Extensions.VE2.Windowed.CombinedErase

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf

theorem ready_of_live (source : Source) (wz A n δ bound : ℕ) (bs : List Block)
    (good : Good source wz A n δ bound bs)
    {w : ℕ} {H : Wired.Heap} {x z : ℕ → Bool} {t : Model.qs.Basis}
    (live : Live w wz H x z t) (forwardRoom : n + δ ≤ H.next)
    (reverseRoom : bound ≤ H.next) : Ready source A t bs := by
  induction bs with
  | nil => exact True.intro
  | cons b bs ih =>
    rw [Good] at good
    obtain ⟨hb, _, tail⟩ := good
    rw [Ready]
    refine ⟨?_, ih tail⟩
    intro q hq
    have helper {cap : ℕ} {S : List ℕ} (layout : Layout source wz A cap b S)
        (room : cap ≤ H.next) (mem : q ∈ S) : RegEncoding.bit q t = false := by
      have below := layout.support q (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr mem))))
      exact live.clean q (layout.scratch q mem) (lt_of_lt_of_le below room)
    simp only [ports, List.mem_append] at hq
    rcases hq with (word | fwd) | rev
    · obtain ⟨lo, hi⟩ := hb.word q word
      exact live.clean q lo (lt_of_lt_of_le hi ((Nat.le_add_right n δ).trans forwardRoom))
    · exact helper hb.forward forwardRoom fwd
    · exact helper hb.reverse reverseRoom rev

#print axioms ready_of_live

theorem measured_visits (source : Source) (τ : ℚ) (wz A n δ bound : ℕ)
    (bs : List Block) (w : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A)
    (partition : (bs.map Block.B).flatten.Perm (List.range wz))
    (mono : wz ≤ n) (fits : δ ≤ A) (good : Good source wz A n δ bound bs)
    (reverseRoom : bound ≤ (SparseJoin.joined source τ wz A n (bs.map Block.B)
      (Q source τ wz A bs)).next) :
    let chunks := bs.map Block.B
    let f := Q source τ wz A bs
    let u := U source τ wz A bs
    let H := SparseJoin.joined source τ wz A n chunks f
    let G := (Wired.compileSparse source τ wz A n chunks).prog
    let p := eraseProgram w A H G u
    let cols := ChunkLaw.columns τ wz A chunks (fun _ => false)
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    Static (n + δ) (cost bs) f ∧ Static bound (cost bs) u ∧
      H.next = n + A + counts.2 ∧
      Within (fun q => q < n + A + counts.2 + w + 64) p ∧
      p.tcost = 4 * cost bs + 4 * counts.1 + 122 * (w + 1) + 4 * cost bs ∧
      p.numMeas = cost bs + 30 * (w + 1) + counts.1 + cost bs ∧
      MeasuredOn τ w wz A H p := by
  intro chunks f u H G p cols counts
  have hq := borrowed_query source τ wz A n δ bound bs mono good
  have frontier : H.next = n + A + counts.2 :=
    (SparseJoin.borrowed_sparse_realized source τ wz A n δ chunks f partition fits hq).2.1
  have forwardRoom : n + δ ≤ H.next := by
    rw [frontier]
    exact (Nat.add_le_add_left fits n).trans (Nat.le_add_right _ _)
  obtain ⟨sf, su⟩ := passes_static source τ wz A n δ bound bs good
  have support : Within (fun q => q < H.next) u :=
    within_mono (fun _ h => lt_of_lt_of_le h reverseRoom) su.support
  have roundTrip : ∀ (t : Model.qs.Basis) (x z : ℕ → Bool), Live w wz H x z t →
      EncodeY.Runs Model.qs (f ++ u) t t := by
    intro t x z live
    exact trip source τ wz A n δ bound bs good t
      (ready_of_live source wz A n δ bound bs good live forwardRoom reverseRoom)
  obtain ⟨_, footprint, charge, records, measured⟩ :=
    SparseJoin.measured_borrowed_erase source τ wz A n δ chunks f u w hw hA
      partition fits hq su.pure support roundTrip
  refine ⟨sf, su, frontier, footprint, ?_, ?_, measured⟩
  · exact charge.trans (by rw [show f.tcost = 4 * cost bs from sf.tcost,
      show u.tcost = 4 * cost bs from su.tcost])
  · exact records.trans (by rw [show f.numMeas = cost bs from sf.meas,
      show u.numMeas = cost bs from su.meas])

#print axioms measured_visits

end Shor.VE2.Native.Visit
