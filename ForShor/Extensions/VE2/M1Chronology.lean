import ForShor.Extensions.VE2.M1ShortLog
import ForShor.Extensions.VE2.M1ScanInverse

/-! Dynamic serialization. `scan R y j` is computed from the physical log `y`
alone. Its second component counts emissions strictly before virtual slot `j`.
The reconstructed zeros in its first component are never physical writes. -/
namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}

def physical (R : RunLayout) (x : Record) : Record :=
  keepMain ((List.range x.length).map (skipped R x)) x

def scan (R : RunLayout) (y : Record) : ℕ → Record × ℕ
  | 0 => ([], 0)
  | j+1 =>
    let p := scan R y j
    if skipped R p.1 j then (p.1 ++ [false], p.2)
    else (p.1 ++ [y.getD p.2 false], p.2 + 1)

def cursor (R : RunLayout) (y : Record) (j : ℕ) := (scan R y j).2

def ValidLog (R : RunLayout) (x : Record) : Prop :=
  ∀ j < x.length, skipped R x j = true → x.getD j false = false

/-- Identification with the payload (second component) of WinFinal's packer.
Neither `scan` nor the physical tape is given the first component. -/
theorem physical_pack (R : RunLayout) (x : Record) (hx : x.length = (Slots.pattern 157).length) :
    physical R x = (pack (skipped R x) 0 (Slots.pattern 157) x).2 := by
  have aux (d : ℕ → Bool) (j : ℕ) (m v : Record) (e : v.length = m.length) :
      keepMain ((List.range' j v.length).map d) v = (pack d j m v).2 := by
    induction m generalizing j v with
    | nil => have := List.eq_nil_of_length_eq_zero e; subst v; rfl
    | cons b m ih =>
      cases v with
      | nil => simp at e
      | cons a v =>
        have tail := ih (j+1) v (Nat.succ.inj e)
        cases hd : d j <;> simp [pack, List.range'_succ, keepMain, hd, tail]
  simpa only [physical, List.range_eq_range'] using aux (skipped R x) 0 _ _ hx

theorem flag_live (h : R.Linked S) (x : Record) {i : ℕ} (hi : i < R.sched.length) :
    skipped R x (R.oFlag i) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have e := skipped_aux h bad
  have len : R.sched.length = 157 := by rw [h.shape.sched, sched31_length]
  obtain ⟨t, ht⟩ := Slots.split_pattern (show i < 157 by omega)
  have eq : Slots.pattern 157 = Slots.front i ++ false ::
      (List.replicate 1497845 true ++ List.replicate 524288 false ++
       List.replicate (Slots.after i) true ++ List.replicate (Slots.width i) false ++ t) := by
    simp only [ht, Slots.front, Slots.block, List.append_assoc, List.cons_append, List.nil_append]
  rw [eq, ((Slots.route_iff h.shape).mp h.slots).oFlag i hi, ← (Slots.front_size i).1,
    List.getElem?_append_right le_rfl, Nat.sub_self] at e
  exact Bool.false_ne_true (Option.some.inj (show some false = some true from e))

open Participant.Tape

theorem flag_live_on (fit : EraseFits R) (slots : R.Slots) (x : Record)
    {i : ℕ} (hi : i < R.sched.length) : skipped R x (R.oFlag i) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have e := skipped_aux_on fit slots bad
  obtain ⟨flag, t, block⟩ := flag_block_on fit slots hi
  exact Bool.false_ne_true (Option.some.inj ((flag_block_bits flag block).1.symm.trans e))

/-- A decision never depends on the suppressed value or a future flag. -/
theorem causal {x x' : Record} {j : ℕ}
    (he : ∀ i < R.sched.length, R.oFlag i < j → x.getD (R.oFlag i) false = x'.getD (R.oFlag i) false) :
    skipped R x j = skipped R x' j := by
  apply Bool.eq_iff_iff.mpr
  simp only [skipped, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  by_cases hj : R.oFlag i < j
  · rw [he i hi hj]
  · simp [show ¬ R.oFlag i + 1 ≤ j by omega]

theorem skipped_append (R : RunLayout) (x t : Record) {j : ℕ} (hj : j ≤ x.length) :
    skipped R (x ++ t) j = skipped R x j :=
  causal fun _ _ h => List.getD_append _ _ _ _ (h.trans_le hj)

theorem physical_snoc (R : RunLayout) (x : Record) (v : Bool) :
    physical R (x ++ [v]) = physical R x ++ (if skipped R x x.length then [] else [v]) := by
  have prev : (List.range x.length).map (skipped R (x ++ [v])) =
      (List.range x.length).map (skipped R x) :=
    List.map_congr_left fun _ hj => skipped_append R x _ (List.mem_range.mp hj).le
  rw [physical, List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton, prev, skipped_append R x _ le_rfl, keepMain_append _ _ _ _ (by simp)]
  cases skipped R x x.length <;> rfl

/-- Scanning an arbitrary extension of an emitted prefix consumes exactly that
prefix. It recovers every retained bit, even for noncanonical virtual inputs. -/
theorem scan_prefix_of_live
    (liveFlag : ∀ (v : Record) {i : ℕ}, i < R.sched.length → skipped R v (R.oFlag i) = false)
    (x : Record) (tail : Record) :
    let p := scan R (physical R x ++ tail) x.length
    p.1.length = x.length ∧ p.2 = (physical R x).length ∧
    ∀ j < x.length, p.1.getD j false = if skipped R x j then false else x.getD j false := by
  induction x using List.reverseRecOn generalizing tail with
  | nil => exact ⟨rfl, rfl, fun j hj => by simp at hj⟩
  | append_singleton x v ih =>
    let block := if skipped R x x.length then [] else [v]
    let p := scan R (physical R x ++ (block ++ tail)) x.length
    obtain ⟨hlen, hpos, bits⟩ := ih (block ++ tail)
    have guard : skipped R p.1 x.length = skipped R x x.length := by
      apply causal
      intro i hi hlo
      exact (bits _ hlo).trans (by rw [liveFlag x hi]; rfl)
    have result : scan R (physical R (x ++ [v]) ++ tail) (x ++ [v]).length =
        (p.1 ++ [if skipped R x x.length then false else v], (physical R (x ++ [v])).length) := by
      rw [List.length_append, List.length_singleton, physical_snoc, List.append_assoc, scan]
      change (if skipped R p.1 x.length then (p.1 ++ [false], p.2)
        else (p.1 ++ [(physical R x ++ (block ++ tail)).getD p.2 false], p.2 + 1)) = _
      change p.2 = _ at hpos
      rw [guard, hpos]
      cases e : skipped R x x.length <;> simp [block, e, List.getD_eq_getElem?_getD]
    dsimp only
    rw [result]
    change p.1.length = _ at hlen
    refine ⟨by simp [hlen], rfl, ?_⟩
    intro j hj
    have le : j ≤ x.length := by simp at hj; omega
    rw [skipped_append R x _ le]
    rcases le.eq_or_lt with rfl | lt
    · simp [List.getD_eq_getElem?_getD, hlen]
    · rw [List.getD_append _ _ _ _ (lt.trans_eq hlen.symm), List.getD_append _ _ _ _ lt]
      exact bits _ lt

theorem scan_prefix (h : R.Linked S) (x : Record) (tail : Record) :
    let p := scan R (physical R x ++ tail) x.length
    p.1.length = x.length ∧ p.2 = (physical R x).length ∧
    ∀ j < x.length, p.1.getD j false = if skipped R x j then false else x.getD j false :=
  scan_prefix_of_live (R := R) (flag_live h) x tail

theorem scan_prefix_on (fit : EraseFits R) (slots : R.Slots) (x tail : Record) :
    let p := scan R (physical R x ++ tail) x.length
    p.1.length = x.length ∧ p.2 = (physical R x).length ∧
    ∀ j < x.length, p.1.getD j false = if skipped R x j then false else x.getD j false :=
  scan_prefix_of_live (R := R) (flag_live_on fit slots) x tail

/-- On the supported (zero-padded) histories an actual online inverse exists.
This is not equality between the physical record and the virtual record. -/
theorem scan_valid (h : R.Linked S) {x : Record} (hx : ValidLog R x) (tail : Record) :
    scan R (physical R x ++ tail) x.length = (x, (physical R x).length) := by
  obtain ⟨hl, hc, hb⟩ := scan_prefix h x tail
  refine Prod.ext ?_ hc
  apply List.ext_getElem hl
  intro j hj hj'
  have e := hb j hj'
  have hw : (if skipped R x j then false else x.getD j false) = x.getD j false := by
    split
    · exact (hx j hj' ‹_›).symm
    · rfl
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj', Option.getD_some] using e.trans hw

/-- Padded prefixes reconstruct exactly, so the inverse itself needs no layout link. -/
theorem scan_valid_on {x : Record} (hx : ValidLog R x) (tail : Record) :
    scan R (physical R x ++ tail) x.length = (x, (physical R x).length) :=
  scan_padded_inverse (skipped R) (physical R) (scan R)
    (fun v t _ h => skipped_append R v t h) rfl (physical_snoc R)
    (fun _ => rfl) (fun _ _ => rfl) x tail hx

/-- Every nonsuppressed reference, including a later invocation's local key,
is read from its branch-dependent physical address. -/
theorem address_live (h : R.Linked S) (x : Record) {j : ℕ} (hj : j < x.length)
    (keep : skipped R x j = false) :
    cursor R (physical R x) j < (physical R x).length ∧
    (physical R x).getD (cursor R (physical R x) j) false = x.getD j false := by
  have sub (a t : Record) : ∃ b, physical R (a ++ t) = physical R a ++ b := by
    induction t using List.reverseRecOn with
    | nil => exact ⟨[], by simp⟩
    | append_singleton t v ih =>
      obtain ⟨b, hb⟩ := ih
      rw [← List.append_assoc, physical_snoc, hb, List.append_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨a, v, t, rfl, rfl⟩ : ∃ a : Record, ∃ v : Bool, ∃ t : Record,
      x = a ++ [v] ++ t ∧ j = a.length := by
    refine ⟨x.take j, x[j], x.drop (j+1), ?_, by simp [hj.le]⟩
    rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
  obtain ⟨b, hb⟩ := sub (a ++ [v]) t
  rw [List.append_assoc, skipped_append R a _ le_rfl] at keep
  rw [physical_snoc, keep] at hb
  simp only [Bool.false_eq_true, ite_false, List.append_assoc] at hb
  rw [List.append_assoc, hb, cursor, (scan_prefix h a ([v] ++ b)).2.1]
  simp [List.getD_eq_getElem?_getD]

theorem read_live (h : R.Linked S) (x : Record) {j : ℕ} (hj : j < x.length)
    (keep : skipped R x j = false) :
    (physical R x).getD (cursor R (physical R x) j) false = x.getD j false :=
  (address_live h x hj keep).2

end Shor.VE2.Native.M1
