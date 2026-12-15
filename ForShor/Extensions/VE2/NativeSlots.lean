import ForShor.Extensions.VE2.LoweredDag
import ForShor.Extensions.VE2.LoweredWindow

namespace Shor.VE2.Native.Slots

def width (i : ℕ) := if i < 14 then 27 else 26
def offset (i : ℕ) := min i 14 * 27 + (i - 14) * 26
def compact (i : ℕ) := offset i + i * 524289
def start (i : ℕ) := min i 14 * 3798378 + (i - 14) * 3265897
def before (i : ℕ) := if i < 14 then 1751645 else 1227357
def after (i : ℕ) := if i < 14 then 24572 else 16380
def flag (i : ℕ) := start i + before i
def erase (i : ℕ) := flag i + 1 + 1497845
def read (i : ℕ) := erase i + 524288 + after i
def bit (t : ℕ) := if t < 378 then read (t / 27) + t % 27
  else read (14 + (t - 378) / 26) + (t - 378) % 26

structure Routed (R : RunLayout) : Prop where
  oFlag : ∀ i < R.sched.length, R.oFlag i = flag i
  oErase : ∀ i < R.sched.length, R.oErase i = erase i
  slot : ∀ t < offset R.sched.length, R.slot t = bit t

def install (R : RunLayout) : RunLayout := { R with oFlag := flag, oErase := erase, slot := bit }
theorem installed (R : RunLayout) : Routed (install R) := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
theorem install_shape {R : RunLayout} (h : R.Shape) : (install R).Shape :=
  ⟨h.n,h.m,h.k,h.g,h.p,h.N,h.data,h.work,h.bank,h.cat,h.pool,h.hp,h.sched,h.nodup⟩

def block (i : ℕ) : List Bool := List.replicate (before i) true ++ [false] ++
  List.replicate 1497845 true ++ List.replicate 524288 false ++
  List.replicate (after i) true ++ List.replicate (width i) false
def pattern (m : ℕ) := (List.range m).flatMap block

theorem next (i : ℕ) : start (i+1) = read i + width i := by
  unfold read erase flag start before after width
  split_ifs <;> omega
theorem next_offset (i : ℕ) : offset (i+1) = offset i + width i := by
  unfold offset width; split <;> omega
theorem next_compact (i : ℕ) : compact (i+1) = compact i + 524289 + width i := by
  unfold compact; rw [next_offset]; omega
theorem in_range {i m j : ℕ} (hi : i < m) (hj : j < width i) : offset i + j < offset m := by
  have hm : Monotone offset := monotone_nat_of_le_succ fun k => by rw [next_offset]; omega
  have he := hm (show i+1 ≤ m from hi)
  rw [next_offset] at he; omega
theorem bit_at {i j : ℕ} (hj : j < width i) : bit (offset i + j) = read i + j := by
  unfold width at hj
  unfold bit offset
  split at hj
  · rw [ite_eq_left (by omega), show (min i 14 * 27 + (i - 14) * 26 + j) / 27 = i by omega]
    exact congrArg (read i + ·) (by omega)
  · rw [ite_eq_right (by omega), show 14 + (min i 14 * 27 + (i - 14) * 26 + j - 378) / 26 = i by omega]
    exact congrArg (read i + ·) (by omega)

theorem bit_strict : StrictMono bit := by
  apply strictMono_nat_of_lt_succ
  intro t
  unfold bit read erase flag start before after
  split_ifs <;> omega

theorem width_at {R : RunLayout} (h : R.Shape) {i : ℕ} (hi : i < R.sched.length) :
    R.sched.getD i 0 = width i := by
  rw [h.sched] at hi ⊢
  simp only [sched31, List.length_append, List.length_replicate] at hi
  rw [sched31, List.getD_eq_getElem?_getD]
  by_cases e : i < 14
  · rw [List.getElem?_append_left (by simpa using e)]
    rw [List.getElem?_replicate, ite_eq_left e, width, ite_eq_left e]; rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    rw [List.length_replicate,List.getElem?_replicate, ite_eq_left (by omega),width,ite_eq_right e]; rfl

theorem offset_at {R : RunLayout} (h : R.Shape) {i : ℕ} (hi : i ≤ R.sched.length) :
    R.offset i = offset i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [next_offset, ← ih (by omega), ← width_at h hi, RunLayout.offset, RunLayout.offset,
      List.take_succ_eq_append_getElem hi, List.sum_append, List.getD_eq_getElem _ _ hi]
    simp

theorem boundaries : (flag 0,erase 0,bit 0) = (1751645,3249491,3798351) ∧
    (bit 377, start 14, flag 14, erase 14, bit 378) = (53177291,53177292,54404649,55902495,56443163) ∧
    (bit 4095,start 157,compact 157,offset 157) = (520200562,520200563,82317469,4096) := by decide +kernel
end Shor.VE2.Native.Slots
