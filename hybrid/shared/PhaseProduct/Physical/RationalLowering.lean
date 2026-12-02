import Mathlib.Algebra.BigOperators.ModEq
import PhaseProduct.Physical.KMY
import PhaseProduct.Rational
import PhaseProduct.Physical.MixedTrace
import PhaseProduct.Physical.GridSlot

namespace PhaseProduct.Physical.RationalLowering

open PhaseProduct.Rational

variable {Q : Type} [DecidableEq Q] {e : Authority Q}

/-- The states at checkpoints can differ from each other and from the initial
state. The child slots consume their actual decoded physical operands. -/
theorem checkpoint_sum {sl : Slot} {k m n : ℕ} (d : Data sl k m n) (v : Input sl)
    (actual : (i : Fin n) → Input (d.child i))
    (left : ∀ i, decode (d.child i).left (actual i).x = decode (d.child i).left (d.args i v).x)
    (right : ∀ i, decode (d.child i).right (actual i).z = decode (d.child i).right (d.args i v).z)
    (control : ∀ i, enabled (d.child i) (actual i) = enabled (d.child i) (d.args i v)) :
    ∑ i, spec (d.child i) (actual i) = spec sl v := by
  have hc := congrFun (d.family.correct (fun i => spec (d.child i)) (fun _ => rfl)) v
  change ∑ i, spec (d.child i) (d.args i v) = spec sl v at hc
  simpa only [spec, left, right, control] using hc

/-- Source-specific row proofs may link the decoded physical values directly
to the scaled evaluations, including negative scales and distinct x/z scales. -/
theorem scaled_checkpoints {sl : Slot} {k m n : ℕ} (d : Data sl k m n)
    (v : Input sl) (actual : (i : Fin n) → Input (d.child i))
    (left : ∀ i, (decode (d.child i).left (actual i).x : ℚ) = d.sx i * eval (d.rowX i) (d.x v.x))
    (right : ∀ i, (decode (d.child i).right (actual i).z : ℚ) = d.sz i * eval (d.rowZ i) (d.z v.z))
    (ctrl : ∀ i, enabled (d.child i) (actual i) = enabled sl v) :
    ∑ i, spec (d.child i) (actual i) = spec sl v := by
  apply checkpoint_sum d v actual
  · intro i
    exact_mod_cast (left i).trans (d.leftRow i v).symm
  · intro i
    exact_mod_cast (right i).trans (d.rightRow i v).symm
  · intro i
    exact (ctrl i).trans (d.controls i v).symm

/-- The mixed trace is a single fixed scoped circuit. The ledger follows its
literal ordered execution and restoration includes the complete root state. -/
def invocation {supply : RootSupply Q} {sl : Slot} {k m n : ℕ}
    (id : String) (admission : RootAdmission supply e) (view : GridView e sl)
    (d : Data sl k m n) (trace : MixedTrace e)
    (loans : trace.body.StrictLoans (some supply))
    (ready : ∀ s, Clean e.role s → trace.Ready s)
    (actual : (i : Fin n) → Bits Q → Input (d.child i))
    (ledger : ∀ s, Clean e.role s → run trace.program s =
      (s, ∑ i, spec (d.child i) (actual i s)))
    (left : ∀ s, Clean e.role s → ∀ i, (decode (d.child i).left (actual i s).x : ℚ) =
      d.sx i * eval (d.rowX i) (d.x (view.input (toLogical e.role s)).x))
    (right : ∀ s, Clean e.role s → ∀ i, (decode (d.child i).right (actual i s).z : ℚ) =
      d.sz i * eval (d.rowZ i) (d.z (view.input (toLogical e.role s)).z))
    (ctrl : ∀ s, Clean e.role s → ∀ i, enabled (d.child i) (actual i s) =
      enabled sl (view.input (toLogical e.role s))) :
    MixedTrace.Invocation supply e (fun v => spec sl (view.input v)) where
  rootId := id
  admission := admission
  trace := trace
  ready := ready
  loans := loans
  exact s hs := by
    rw [ledger s hs, scaled_checkpoints d _ (fun i => actual i s) (left s hs) (right s hs) (ctrl s hs)]

/-- Independent restoring checkpoint regions compose in the supplied order.
Their proof may invoke an arbitrary compute/phase/uncompute sandwich internally. -/
theorem sequence_checkpoints (n : ℕ) (calls : Fin n → MixedTrace e) (s : Bits Q)
    (angle : Fin n → ℚ)
    (oks : ∀ i, (calls i).Ready s ∧ run (calls i).program s = (s, angle i)) :
    let trace := MixedTrace.sequence e (List.ofFn calls)
    trace.Ready s ∧ run trace.program s = (s, ∑ i, angle i) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Fin.sum_univ_zero]
    exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    have tail := ih (fun i => calls i.succ) (fun i => angle i.succ) (fun i => oks i.succ)
    exact ⟨⟨(oks 0).1, by simpa only [(oks 0).2] using tail.1⟩,
      MixedTrace.seq_run _ _ _ _ _ _ _ (oks 0).2 tail.2⟩

omit [DecidableEq Q] in
/-- The logical two's-complement and unsigned interpretations of an ordered
physical register represent the same residue. At the sign bit their weights
differ by exactly the register modulus. -/
theorem decode_modular (qs : List Q) (signed : Bool) (s : Bits Q) :
    Int.ModEq ((2 : ℤ)^qs.length)
      (decode ⟨qs.length,signed⟩ (fun i => s (qs.get i))) (ScaledAdd.value s qs) := by
  have agree (ws : List Q) : (ScaledAdd.value s ws : ℚ) = KMY.value ws s := by
    induction ws with
    | nil => rfl
    | cons q ws ih =>
      cases h : s q <;> simp [ScaledAdd.value,KMY.value,h,bitVal,ih]
  have raw : ScaledAdd.value s qs = decode ⟨qs.length,false⟩ (fun i => s (qs.get i)) := by
    exact_mod_cast (agree qs).trans (KMY.value_decode qs s)
  rw [raw]
  unfold decode
  apply Int.ModEq.sum
  intro i _
  apply Int.ModEq.mul_right
  simp only [weight,Bool.false_and,Bool.false_eq_true,ite_false]
  split_ifs with hi
  · have last : i.val + 1 = qs.length := of_decide_eq_true (Bool.and_eq_true_iff.mp hi).2
    apply Int.modEq_of_dvd
    refine ⟨1, ?_⟩
    calc (2 : ℤ)^i.val - -(2^i.val) = 2^(i.val+1) * 1 := by rw [pow_succ]; ring
         _ = _ := by rw [last]
  · rfl

private theorem decode_last (n : ℕ) (signed : Bool) (x : PhaseProduct.Bits ⟨n+1,signed⟩) :
    decode ⟨n+1,signed⟩ x = decode ⟨n,false⟩ (fun i => x i.castSucc) +
      (if signed then -((2:ℤ)^n) else 2^n) * digit (x (Fin.last n)) := by
  unfold decode
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hn : i.val ≠ n := ne_of_lt i.isLt
    simp [weight, hn]
  · simp [weight]

theorem unsigned_bounds (n : ℕ) (x : PhaseProduct.Bits ⟨n,false⟩) :
    0 ≤ decode ⟨n,false⟩ x ∧ decode ⟨n,false⟩ x < (2:ℤ)^n := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have low := ih (fun i => x i.castSucc)
    have pos : (0:ℤ) < 2^n := by positivity
    have bounds (a : ℤ) (ha : 0 ≤ a ∧ a < 2^n) (b : Bool) :
        0 ≤ a + 2^n * digit b ∧ a + 2^n * digit b < 2^(n+1) := by
      cases b <;> simp [digit,pow_succ] <;> omega
    rw [decode_last]
    exact bounds _ low _

theorem signed_bounds (n : ℕ) (x : PhaseProduct.Bits ⟨n+1,true⟩) :
    -((2:ℤ)^n) ≤ decode ⟨n+1,true⟩ x ∧ decode ⟨n+1,true⟩ x < (2:ℤ)^n := by
  have low := unsigned_bounds n (fun i => x i.castSucc)
  have pos : (0:ℤ) < 2^n := by positivity
  have bounds (a : ℤ) (ha : 0 ≤ a ∧ a < 2^n) (b : Bool) :
      -(2^n) ≤ a + -(2^n) * digit b ∧ a + -(2^n) * digit b < 2^n := by
    cases b <;> simp [digit] <;> omega
  rw [decode_last]
  exact bounds _ low _

/-- Modular ScaledAdd can implement exact signed or unsigned arithmetic. The
interval is selected by its lower bound, and each decoded operand supplies
its congruence to the physical bits. The interval has full register size. -/
theorem exact_interval {c : Q} {src dst : List Q} {a : ℤ} {p : Circuit Q}
    (H : ScaledAdd.Spec c src dst a p) (s : Bits Q) (hc : s c = false)
    (x y result low : ℤ)
    (hx : Int.ModEq ((2 : ℤ)^dst.length) x (ScaledAdd.value s src))
    (hy : Int.ModEq ((2 : ℤ)^dst.length) y (ScaledAdd.value s dst))
    (hout : Int.ModEq ((2 : ℤ)^dst.length) result (ScaledAdd.value (run p s).1 dst))
    (rlo : low ≤ result) (rhi : result < low + (2 : ℤ)^dst.length)
    (lo : low ≤ y + a*x) (hi : y + a*x < low + (2 : ℤ)^dst.length) :
    result = y + a*x := by
  have hp : Int.ModEq ((2 : ℤ)^dst.length) (ScaledAdd.value (run p s).1 dst)
      (ScaledAdd.value s dst + a * ScaledAdd.value s src) := by
    unfold Int.ModEq
    rw [H.modular s hc, Int.emod_emod]
  have eqv := (hout.trans hp).trans (hy.add (hx.mul_left a)).symm
  have offset := eqv.sub (Int.ModEq.refl (n := (2:ℤ)^dst.length) low)
  change (result-low) % _ = (y+a*x-low) % _ at offset
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at offset
  omega

#print axioms scaled_checkpoints
#print axioms invocation
#print axioms sequence_checkpoints
#print axioms unsigned_bounds
#print axioms signed_bounds
#print axioms decode_modular
#print axioms exact_interval

end PhaseProduct.Physical.RationalLowering
