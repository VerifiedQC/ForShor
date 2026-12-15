/- VE-2 compact-record hybrid. Keep the true full-phase prefix intact and
omit the flag and bank instruments only from the suffix. -/
import ForShor.Extensions.VE2.ReadoutProjection
import ForShor.Extensions.VE2.CatalystBody

namespace Shor.VE2.Run

open Compose

variable {η : ℝ} (S : ℕ → Setup η)

abbrev idealG (i : ℕ) := (S i).w.idealWindow

def barePre (i : ℕ) : MGateX := .seq (.unitary (H_reg (addr S i))) (.unitary (idealG S i))

def bareRound (n i : ℕ) : MGateX :=
  .seq (barePre S i) (Readout.readout (addr S) (bank S) n id i)

/-- Indices `n, …, M-1`: all later readouts use the map with `n` insertions. -/
def bareTail (M n : ℕ) : MGateX := chain (((List.range M).drop n).map (bareRound S n))

private theorem tail_obliv (n : ℕ) (l : List ℕ) :
    Obliv (flag S n) (1 + (bank S n).width)
      (chain (l.map (bareRound S (n + 1)))) (chain (l.map (bareRound S n))) := by
  induction l with
  | nil => exact .unitary _
  | cons i l ih =>
    exact .seq (.seq (.seq (.unitary _) (.unitary _))
      (Readout.obliv_window (addr S) (bank S) n id _ _ _)) ih

/-- Future insertions cannot change any earlier feed-forward phase. -/
theorem readout_stable {M n : ℕ} (hn : n < M) :
    Readout.readout (addr S) (bank S) M id n = Readout.readout (addr S) (bank S) (n + 1) id n := by
  have agree (u : ℕ) (hu : u < offset S (n + 1)) : pos S M u = pos S (n + 1) u := by
    obtain ⟨i, hi, t, ht, rfl⟩ := locate S hu
    rw [pos_at S (show i < M by omega) ht, pos_at S hi ht]
  have angle (t : ℕ) (ht : t < (addr S n).width) :
      ffAngleAt (pos S M) (offset S n + t) (offset S n + t) =
      ffAngleAt (pos S (n + 1)) (offset S n + t) (offset S n + t) := by
    funext r
    unfold ffAngleAt
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have := (Finset.mem_Ico.mp hu).2
    rw [agree u (by rw [offset_succ]; omega)]
  have aux (j : ℕ) (hj : j ≤ (addr S n).width) :
      Readout.windowBitsAt (pos S M) id (addr S n) (offset S n) j =
      Readout.windowBitsAt (pos S (n + 1)) id (addr S n) (offset S n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Readout.windowBitsAt, ih (by omega), Readout.readBit, id_eq, Readout.phaseAt,
        angle j hj]
  exact aux _ le_rfl

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem bareTail_zero (M : ℕ) (ψ : MState qs) :
    (bareTail S M 0).eval ψ = (W1.windowReadout (addr S) (idealG S) M).eval ψ := by
  unfold bareTail
  rw [List.drop_zero, eval_chain]
  induction M with
  | zero => funext r; simp [runSteps, W1.windowReadout, QSemantics.eval_id]
  | succ i ih =>
    rw [List.range_succ, List.map_append, Catalyst.run_append, ih]
    change (Readout.windowBitsAt id id (addr S i) (offset S i) (addr S i).width).eval
      ((barePre S i).eval _) = _
    rw [Readout.full_eq_w1]
    rfl

theorem bareTail_mass (M n : ℕ) {ψ : MState qs} (h : HasSum (recordProb ψ) 1) :
    HasSum (recordProb ((bareTail S M n).eval ψ)) 1 := by
  rw [bareTail, eval_chain]
  refine sf_hasSum_runSteps qs _ ?_ h
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨⟨trivial, trivial⟩, Readout.isom_windowBitsAt _ _ _ _ _⟩

/-- The one local embedding is propagated through the actual current readout,
every later ideal gate/readout, then the record-independent terminal inverse. -/
theorem bareTail_emb {M n : ℕ} (hn : n < M) {ψ : MState qs} {c : Record → ℂ} (L : LowGate)
    (he : Emb (flag S n) (1 + (bank S n).width) c
      ((pre S true n).eval ψ) ((barePre S n).eval ψ)) :
    Emb (flag S n) (1 + (bank S n).width) c
      ((Catalyst.step L).eval ((bareTail S M (n + 1)).eval ((round S M true n).eval ψ)))
      ((Catalyst.step L).eval ((bareTail S M n).eval ψ)) := by
  have hd : (List.range M).drop n = n :: (List.range M).drop (n + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hn : n < (List.range M).length), List.getElem_range]
  have hread := (Readout.obliv_window (addr S) (bank S) n id (addr S n) (offset S n)
    (addr S n).width).emb he
  have htail := (tail_obliv S n ((List.range M).drop (n + 1))).emb hread
  have hl : Obliv (flag S n) (1 + (bank S n).width) (Catalyst.step L) (Catalyst.step L) :=
    .ffLow (fun _ _ _ _ => rfl)
  rw [round, show look true = id from rfl, readout_stable S hn, bareTail, bareTail, hd]
  exact hl.emb htail

end Shor.VE2.Run
