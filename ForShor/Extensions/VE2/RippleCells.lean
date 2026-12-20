import ForShor.Extensions.VE2.BasisTrace
import ForShor.Extensions.VE2.PhaseFuse
import ForShor.Extensions.VE2.HeapSweep

/-! Native ripple cells: staging, optional phase reads and measured erasure. -/
open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.RippleLaw

open BasisTrace

structure Cell where
  a : ℕ
  b : ℕ
  d : ℕ

def wires (ts : List Cell) : List ℕ := ts.flatMap fun t => [t.a, t.b, t.d]

def Apart (c : ℕ) (ts : List Cell) : Prop := (c :: wires ts).Nodup

variable {B : Type*} [RegEncoding B]

def Clean (ts : List Cell) (x : B) : Prop :=
  ∀ t ∈ ts, RegEncoding.bit t.d x = false

def word (port : Cell → ℕ) (ts : List Cell) (x : B) : ℕ :=
  HeapSweep.value (ts.map fun t => RegEncoding.bit (port t) x)

def total (c : ℕ) (ts : List Cell) (x : B) : ℕ :=
  word Cell.b ts x + word Cell.a ts x + (RegEncoding.bit c x).toNat

noncomputable def carryPhase (c : ℕ) (ts : List Cell) (x : B) : ℂ :=
  Grad.kick 3 (↑(total c ts x / 2 ^ ts.length) : ℤ)

/-- Exactly the destination bits may change. In particular c, all a, all d and
every spectator are framed; d is returned clean. Index zero is the LSB. -/
structure Output (c : ℕ) (ts : List Cell) (x y : B) : Prop where
  bits : ∀ i : Fin ts.length,
    RegEncoding.bit (ts.get i).b y = (total c ts x).testBit i.val
  low : word Cell.b ts y = total c ts x % 2 ^ ts.length
  frame : ∀ q, q ∉ ts.map Cell.b → RegEncoding.bit q y = RegEncoding.bit q x
  cin : RegEncoding.bit c y = RegEncoding.bit c x
  left : ∀ t ∈ ts, RegEncoding.bit t.a y = RegEncoding.bit t.a x
  restored : Clean ts y

def up (c : ℕ) (t : Cell) : NProg :=
  sf_add_fwd (fun _ => t.a) (fun _ => t.b) (fun j => if j = 0 then c else t.d) 0

def down (c : ℕ) (t : Cell) : NProg :=
  sf_add_bwd (fun _ => t.a) (fun _ => t.b) (fun j => if j = 0 then c else t.d) 0

/-- Ports for bits 30, 31, 32 of the input word in PhaseWord.add order. -/
structure High where
  h30 : ℕ
  h31 : ℕ
  h32 : ℕ

def Independent (t : Cell) : Option High → Prop
  | none => True
  | some h => h.h30 ≠ t.a ∧ h.h31 ≠ t.a ∧ h.h32 ≠ t.a

def upWith (c : ℕ) (t : Cell) : Option High → NProg
  | none => up c t
  | some h => (up c t).take 1 ++
      [.rot h.h30 3 false, .rot h.h31 2 false, .rot h.h32 1 false] ++ (up c t).drop 1

noncomputable def highPhase (x : B) : Option High → ℂ
  | none => 1
  | some h => rotPhase x h.h30 3 false * rotPhase x h.h31 2 false * rotPhase x h.h32 1 false

def ripple : ℕ → List Cell → NProg
  | c, [] => [.rot c 3 false]
  | c, t :: ts => up c t ++ ripple t.d ts ++ down c t

def headProg (c : ℕ) (t : Cell) (ts : List Cell) (slot : Option High) : NProg :=
  upWith c t slot ++ ripple t.d ts ++ down c t

/-! C1 and C2: the cell author's entire interface. Staged records only the four
live ports, so it also describes the state *after* a nontrivial tail. -/

structure Staged (c : ℕ) (t : Cell) (x u : B) : Prop where
  cin : RegEncoding.bit c u = RegEncoding.bit c x
  left : RegEncoding.bit t.a u = (RegEncoding.bit t.a x ^^ RegEncoding.bit c x)
  right : RegEncoding.bit t.b u = (RegEncoding.bit t.b x ^^ RegEncoding.bit c x)
  carry : RegEncoding.bit t.d u =
    ((RegEncoding.bit t.a u && RegEncoding.bit t.b u) ^^ RegEncoding.bit c u)

def UpLaw (B : Type*) [RegEncoding B] : Prop :=
  ∀ (c : ℕ) (t : Cell) (slot : Option High) (x : B),
    Apart c [t] → RegEncoding.bit t.d x = false → Independent t slot →
    let u := sf_runB (upWith c t slot) x
    Trace (upWith c t slot) x u (highPhase x slot) ∧ Staged c t x u ∧
      ∀ q, q ∉ [t.a, t.b, t.d] → RegEncoding.bit q u = RegEncoding.bit q x

def DownLaw (B : Type*) [RegEncoding B] : Prop :=
  ∀ (c : ℕ) (t : Cell) (x v : B), Apart c [t] → Staged c t x v →
    let w := sf_stepB (.cx c t.d) v
    let y := sf_runB (down c t) v
    Ready w (.andAdj t.a t.b t.d true true) ∧ Trace (down c t) v y 1 ∧
      RegEncoding.bit t.a y = RegEncoding.bit t.a x ∧
      RegEncoding.bit t.b y = (RegEncoding.bit t.a x ^^ RegEncoding.bit t.b x ^^
        RegEncoding.bit c x) ∧ RegEncoding.bit t.d y = false ∧
      ∀ q, q ∉ [t.a, t.b, t.d] → RegEncoding.bit q y = RegEncoding.bit q v

private theorem cell_ne {c : ℕ} {t : Cell} (h : Apart c [t]) :
    c ≠ t.a ∧ c ≠ t.b ∧ c ≠ t.d ∧ t.a ≠ t.b ∧ t.a ≠ t.d ∧ t.b ≠ t.d := by
  change [c, t.a, t.b, t.d].Nodup at h
  obtain ⟨hc, tail₁⟩ := List.nodup_cons.mp h
  obtain ⟨ha, tail₂⟩ := List.nodup_cons.mp tail₁
  obtain ⟨hb, _⟩ := List.nodup_cons.mp tail₂
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc ha hb
  exact ⟨hc.1, hc.2.1, hc.2.2, ha.1, ha.2, hb⟩

private theorem bit_cx (c d q : ℕ) (x : B) :
    RegEncoding.bit q (sf_stepB (.cx c d) x) =
      if q = d then RegEncoding.bit d x ^^ RegEncoding.bit c x else RegEncoding.bit q x := by
  simp only [sf_bit_stepB, sf_stepF_cx, Function.update_apply, sf_bits_apply]

private theorem active_bit (b : Bool) (inst : Decidable (b = true)) :
    @decide (b = true) inst = b := by
  cases inst with
  | isTrue h => exact h.symm
  | isFalse h => cases b <;> first | rfl | exact (h rfl).elim

private theorem bit_and (a b d q : ℕ) (x : B) :
    RegEncoding.bit q (sf_stepB (.and a b d true true) x) =
      if q = d then RegEncoding.bit d x ^^ (RegEncoding.bit a x && RegEncoding.bit b x)
      else RegEncoding.bit q x := by
  rw [sf_bit_stepB, sf_stepF_and, Function.update_apply,
    active_bit (sf_bits x a), active_bit (sf_bits x b)] <;> rfl

private theorem bit_adj (a b d q : ℕ) (x : B) :
    RegEncoding.bit q (sf_stepB (.andAdj a b d true true) x) =
      if q = d then RegEncoding.bit d x ^^ (RegEncoding.bit a x && RegEncoding.bit b x)
      else RegEncoding.bit q x := by
  rw [sf_bit_stepB, sf_stepF_andAdj, Function.update_apply,
    active_bit (sf_bits x a), active_bit (sf_bits x b)] <;> rfl

theorem upLaw : UpLaw B := by
  intro c t slot x apart clean independent
  obtain ⟨hca, hcb, hcd, hab, had, hbd⟩ := cell_ne apart
  let s := sf_stepB (.cx c t.a) x
  let r := sf_stepB (.cx c t.b) s
  let g := sf_stepB (.and t.a t.b t.d true true) r
  let u := sf_stepB (.cx c t.d) g
  have fresh : RegEncoding.bit t.d r = false := by
    simp only [r, s, bit_cx, if_neg hbd.symm, if_neg had.symm, clean]
  have first : Ready x (.cx c t.a) := hca
  have second : Ready s (.cx c t.b) := hcb
  have compute : Ready r (.and t.a t.b t.d true true) := ⟨⟨hab, had, hbd⟩, fresh⟩
  have last : Ready g (.cx c t.d) := hcd
  have suffix := ((Trace.bit second).append (Trace.bit compute)).append (Trace.bit last)
  rw [one_mul, one_mul] at suffix
  have endpoint : sf_runB (upWith c t slot) x = u := by
    cases slot with
    | none => rfl
    | some h =>
      change sf_runB [.cx c t.b, .and t.a t.b t.d true true, .cx c t.d]
        (sf_stepB (.rot h.h32 1 false) (sf_stepB (.rot h.h31 2 false)
          (sf_stepB (.rot h.h30 3 false) s))) = u
      simp only [step_rot, sf_runB_cons, sf_runB_nil, u, g, r]
  dsimp only
  rw [endpoint]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · cases slot with
    | none =>
      have tr := (Trace.bit first).append suffix
      rw [one_mul] at tr
      exact tr
    | some h =>
      obtain ⟨h30, h31, h32⟩ := independent
      have read_eq (q j : ℕ) (hq : q ≠ t.a) : rotPhase s q j false = rotPhase x q j false := by
        simp only [rotPhase, s, bit_cx, if_neg hq]
      have rotations := ((Trace.rot s h.h30 3 false).append
        (Trace.rot s h.h31 2 false)).append (Trace.rot s h.h32 1 false)
      have tr := ((Trace.bit first).append rotations).append suffix
      rw [one_mul, mul_one, read_eq _ _ h30, read_eq _ _ h31, read_eq _ _ h32] at tr
      exact tr
  · simp only [u, g, r, s, bit_cx, bit_and, if_neg hcd, if_neg hcb, if_neg hca]
  · simp only [u, g, r, s, bit_cx, bit_and, if_neg had, if_neg hab, ↓reduceIte]
  · simp only [u, g, r, s, bit_cx, bit_and, if_neg hbd, ↓reduceIte, if_neg hab.symm,
      if_neg hca]
  · simp only [u, g, bit_cx, bit_and, ↓reduceIte, if_neg had, if_neg hbd, if_neg hcd,
      fresh, Bool.false_xor]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [u, g, r, s, bit_cx, bit_and, if_neg hq.1, if_neg hq.2.1, if_neg hq.2.2]

theorem downLaw : DownLaw B := by
  intro c t x v apart staged
  obtain ⟨hca, _, hcd, hab, had, hbd⟩ := cell_ne apart
  let w := sf_stepB (.cx c t.d) v
  let e := sf_stepB (.andAdj t.a t.b t.d true true) w
  let z := sf_stepB (.cx c t.a) e
  let y := sf_stepB (.cx t.a t.b) z
  have cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
  have product : RegEncoding.bit t.d w = (RegEncoding.bit t.a w && RegEncoding.bit t.b w) := by
    simp only [w, bit_cx, ↓reduceIte, if_neg had, if_neg hbd, staged.carry, cancel]
  have erase : Ready w (.andAdj t.a t.b t.d true true) := ⟨⟨hab, had, hbd⟩, product⟩
  have cleared : RegEncoding.bit t.d e = false := by
    simp only [e, bit_adj, ↓reduceIte, product, Bool.xor_self]
  have restored : RegEncoding.bit t.a z = RegEncoding.bit t.a x := by
    simp only [z, e, w, bit_cx, bit_adj, ↓reduceIte, if_neg had, if_neg hcd,
      staged.left, staged.cin, cancel]
  have right : RegEncoding.bit t.b z = (RegEncoding.bit t.b x ^^ RegEncoding.bit c x) := by
    simp only [z, e, w, bit_cx, bit_adj, if_neg hab.symm, if_neg hbd, staged.right]
  have endpoint : sf_runB (down c t) v = y := rfl
  dsimp only
  rw [endpoint]
  refine ⟨erase, ?_, ?_, ?_, ?_, ?_⟩
  · have first : Ready v (.cx c t.d) := hcd
    have third : Ready e (.cx c t.a) := hca
    have last : Ready z (.cx t.a t.b) := hab
    have tr := (((Trace.bit first).append (Trace.bit erase)).append (Trace.bit third)).append
      (Trace.bit last)
    rw [one_mul, one_mul, one_mul] at tr
    exact tr
  · simp only [y, bit_cx, if_neg hab, restored]
  · have parity (a b k : Bool) : ((b ^^ k) ^^ a) = (a ^^ b ^^ k) := by
      cases a <;> cases b <;> cases k <;> rfl
    simp only [y, bit_cx, ↓reduceIte, right, restored]
    exact parity _ _ _
  · simp only [y, z, bit_cx, if_neg hbd.symm, if_neg had.symm, cleared]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [y, z, e, w, bit_cx, bit_adj, if_neg hq.1, if_neg hq.2.1, if_neg hq.2.2]

end Shor.VE2.Native.RippleLaw
