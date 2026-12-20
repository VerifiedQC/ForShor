import ForShor.Extensions.VE2.LeafAllowance
import ForShor.Extensions.VE2.NativeU3Forward
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Registers

/-! Native D4 encoder from already computed z wires. All registers are LSB first.
The ket postcondition writes only Y, including at intermediate prefix boundaries. -/

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.EncodeY

structure Layout (s y c : Reg) : Prop where
  equalWidth : s.width = y.width
  positive : 1 ≤ y.width
  carries : c.width + 1 = y.width
  distinct : (s.qubits ++ y.qubits ++ c.qubits).Nodup

/-- The control must survive both loads and the update of Y. -/
def Free (s y : Reg) (u : ℕ) : Prop := u ∉ s.qubits ∧ u ∉ y.qubits

def step (s y c : Reg) (u k : ℕ) : NProg :=
  loadK u s.qubits k ++ addN s.qubits y.qubits c.qubits ++ loadK u s.qubits k

/-- The sign weight in each constant uses the full width, even in a prefix. -/
def encode (s y c : Reg) (wire : ℕ → ℕ) (τ : ℚ) (wz : ℕ) : NProg :=
  (List.range wz).flatMap fun j => step s y c (wire j) (Leaf.encC τ wz y.width j)

private theorem reduceLeft (a b m : ℕ) : (a % m + b) % m = (a + b) % m := by
  rw [Nat.add_mod (a % m) b m, Nat.mod_mod]
  exact (Nat.add_mod a b m).symm

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Exact basis action and both native AND obligations on that input. -/
structure Runs (p : NProg) (x out : qs.Basis) : Prop where
  ket : LowerGateClass.evalL (NProg.coh p) (qs.ket x) = qs.ket out
  adjoints : AndOK p (qs.ket x)
  computes : Forward.CohOK p (qs.ket x)

private theorem runs_append {p q : NProg} {x b out : qs.Basis}
    (hp : Runs qs p x b) (hq : Runs qs q b out) : Runs qs (p ++ q) x out := by
  constructor
  · rw [sf_coh_append, hp.ket, hq.ket]
  · rw [sf_andOK_append, hp.ket]
    exact ⟨hp.adjoints, hq.adjoints⟩
  · rw [Forward.coh_append, hp.ket]
    exact ⟨hp.computes, hq.computes⟩

private theorem load_runs (u k : ℕ) (s : Reg) (hu : u ∉ s.qubits) (x : qs.Basis) :
    Runs qs (loadK u s.qubits k) x (sf_runB (loadK u s.qubits k) x) := by
  have h := sf_ket_and (qs := qs) (loadK u s.qubits k) (sf_u3_loadK_cl _ _ _ hu) x
    (sf_u3_loadK_and _ _ _ _)
  refine ⟨h.1, h.2, ?_⟩
  have cx : ∀ (l : List ℕ) (φ : qs.State),
      Forward.CohOK (l.map fun i => NOp.cx u (gq s.qubits i)) φ := by
    intro l
    induction l with
    | nil => intro φ; trivial
    | cons i l ih => intro φ; exact ⟨trivial, ih _⟩
  exact cx ((List.range s.qubits.length).filter fun i => k.testBit i) _

omit [LowerGateClass qs] in
/-- The same controlled XOR cancels after any disjoint accumulator write. -/
private theorem unload (s y : Reg) (u k v : ℕ) (hu : Free s y u)
    (hsy : ∀ q ∈ s.qubits, q ∉ y.qubits) (x : qs.Basis) :
    sf_runB (loadK u s.qubits k)
      (RegEncoding.writeNat y v (sf_runB (loadK u s.qubits k) x)) =
      RegEncoding.writeNat y v x := by
  apply RegEncoding.basis_ext
  intro q
  rw [sf_bit_runB, sf_u3_runF_loadK u s.qubits k s.nodup hu.1]
  simp only [sf_bits_apply]
  rw [sf_bit_writeNat_out y v _ u hu.2, sf_bit_runB,
    sf_u3_runF_loadK u s.qubits k s.nodup hu.1]
  by_cases hq : q ∈ y.qubits
  · have hqs : q ∉ s.qubits := fun h => hsy q h hq
    rw [RegEncoding.bit_writeNat_in y v _ x q hq]
    simp [hqs]
  · rw [sf_bit_writeNat_out y v _ q hq, sf_bit_writeNat_out y v x q hq,
      sf_bit_runB, sf_u3_runF_loadK u s.qubits k s.nodup hu.1]
    simp [hu.1, sf_bits_apply]

/-- One controlled modular addition. No bound on k: loadK selects its low bits. -/
theorem step_runs (s y c : Reg) (u k : ℕ) (h : Layout s y c) (hu : Free s y u)
    (x : qs.Basis) (hs : RegEncoding.toNat s x = 0) (hc : RegEncoding.toNat c x = 0) :
    Runs qs (step s y c u k) x
      (RegEncoding.writeNat y (((if RegEncoding.bit u x then k else 0) +
        RegEncoding.toNat y x) % 2 ^ y.width) x) := by
  have hd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hd
  obtain ⟨⟨_, _, dsy⟩, _, dc⟩ := hd
  let b := sf_runB (loadK u s.qubits k) x
  have bits (q : ℕ) : RegEncoding.bit q b =
      (RegEncoding.bit q x ^^ (RegEncoding.bit u x &&
        (decide (q ∈ s.qubits) && k.testBit (s.qubits.idxOf q)))) := by
    simp only [b, sf_bit_runB, sf_u3_runF_loadK u s.qubits k s.nodup hu.1, sf_bits_apply]
  have cy : RegEncoding.toNat c b = 0 := by
    refine Eq.trans (sf_toNat_congr c b x ?_) hc
    intro q hq
    have hqs : q ∉ s.qubits := fun e => dc q (List.mem_append_left _ e) q hq rfl
    simp [bits, hqs]
  have yy : RegEncoding.toNat y b = RegEncoding.toNat y x := by
    apply sf_toNat_congr
    intro q hq
    have hqs : q ∉ s.qubits := fun e => dsy q e q hq rfl
    simp [bits, hqs]
  have loaded : RegEncoding.toNat s b =
      (if RegEncoding.bit u x then k else 0) % 2 ^ s.width := by
    apply sf_toNat_eq_of_bits s b _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i hi
    have hm := sf_gq_mem s.qubits i hi
    rw [bits, (sf_toNat_eq_zero_iff s x).mp hs _ hm, decide_eq_true hm, Nat.testBit_mod_two_pow]
    rw [sf_gq_eq s.qubits i hi]
    erw [s.nodup.idxOf_getElem i hi]
    cases RegEncoding.bit u x <;> simp [hi]
  have ha := sf_AddKet qs s y c h.equalWidth h.positive h.carries h.distinct b cy
  rw [loaded, h.equalWidth, yy, reduceLeft] at ha
  let v := ((if RegEncoding.bit u x then k else 0) + RegEncoding.toNat y x) % 2 ^ y.width
  have add : Runs qs (addN s.qubits y.qubits c.qubits) b (RegEncoding.writeNat y v b) :=
    ⟨ha.1, ha.2, Forward.coh_addN (qs := qs) s y c h.equalWidth h.positive h.carries h.distinct b cy⟩
  have result := runs_append qs (runs_append qs (load_runs qs u k s hu.1 x) add)
    (load_runs qs u k s hu.1 (RegEncoding.writeNat y v b))
  have cancel : sf_runB (loadK u s.qubits k) (RegEncoding.writeNat y v b) =
      RegEncoding.writeNat y v x :=
    unload qs s y u k v hu (fun q hq e => dsy q hq q e rfl) x
  rw [cancel] at result
  exact result

/-- Reuse both clean words throughout. Read the original z bits, not a new input
at each iteration. The accumulator is initially zero. -/
theorem encode_runs (s y c : Reg) (wire : ℕ → ℕ) (τ : ℚ) (wz : ℕ)
    (h : Layout s y c) (hu : ∀ j < wz, Free s y (wire j)) (x : qs.Basis)
    (hs : RegEncoding.toNat s x = 0) (hc : RegEncoding.toNat c x = 0)
    (hy : RegEncoding.toNat y x = 0) :
    Runs qs (encode s y c wire τ wz) x
      (RegEncoding.writeNat y (Leaf.encY τ wz y.width (fun j => RegEncoding.bit (wire j) x)) x) := by
  let k := Leaf.encC τ wz y.width
  let block := fun j => step s y c (wire j) (k j)
  let summand := fun j => if RegEncoding.bit (wire j) x then k j else 0
  let total := fun n => ((List.range n).map summand).sum
  have hd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hd
  obtain ⟨⟨_, _, dsy⟩, _, dc⟩ := hd
  have loop (n : ℕ) (hn : n ≤ wz) :
      Runs qs ((List.range n).flatMap block) x
        (RegEncoding.writeNat y (total n % 2 ^ y.width) x) := by
    induction n with
    | zero =>
      have hzero : RegEncoding.writeNat y 0 x = x := by
        simpa only [hy] using RegEncoding.writeNat_toNat y x
      simp only [total, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mod,
        List.flatMap_nil, hzero]
      exact ⟨LowerGateClass.evalL_id _, trivial, trivial⟩
    | succ n ih =>
      have free := hu n hn
      let v := total n % 2 ^ y.width
      let b := RegEncoding.writeNat y v x
      have bs : RegEncoding.toNat s b = 0 :=
        (sf_toNat_writeNat_disj s y v x (fun q hq e => dsy q hq q e rfl)).trans hs
      have bc : RegEncoding.toNat c b = 0 :=
        (sf_toNat_writeNat_disj c y v x
          (fun q hq e => dc q (List.mem_append_right _ e) q hq rfl)).trans hc
      have byval : RegEncoding.toNat y b = v :=
        sf_toNat_writeNat y v x (Nat.mod_lt _ (Nat.two_pow_pos _))
      have bu : RegEncoding.bit (wire n) b = RegEncoding.bit (wire n) x :=
        sf_bit_writeNat_out y v x _ free.2
      have hstep := step_runs qs s y c (wire n) (k n) h free b bs bc
      rw [bu, byval] at hstep
      have sum : (summand n + v) % 2 ^ y.width = total (n + 1) % 2 ^ y.width := by
        unfold v
        rw [Nat.add_comm, reduceLeft (total n) (summand n) (2 ^ y.width)]
        simp [total, List.range_succ, List.sum_append]
      have overwrite (w : ℕ) : RegEncoding.writeNat y w b = RegEncoding.writeNat y w x := by
        apply RegEncoding.basis_ext
        intro q
        by_cases hq : q ∈ y.qubits
        · exact RegEncoding.bit_writeNat_in y w b x q hq
        · rw [sf_bit_writeNat_out y w b q hq, sf_bit_writeNat_out y w x q hq]
          exact sf_bit_writeNat_out y v x q hq
      change Runs qs (block n) b (RegEncoding.writeNat y ((summand n + v) % 2 ^ y.width) b) at hstep
      rw [sum, overwrite] at hstep
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact runs_append qs (ih (Nat.le_of_succ_le hn)) hstep
  exact loop wz le_rfl

omit [LowerGateClass qs] in
/-- A nonempty encoder domain with a live sign control and an actual carry wire. -/
theorem live_control :
    let s : Reg := ⟨[0, 1], by decide⟩
    let y : Reg := ⟨[2, 3], by decide⟩
    let c : Reg := ⟨[4], by decide⟩
    Layout s y c ∧ (∀ j < (1 : ℕ), Free s y 5) ∧
      ∃ x : qs.Basis, RegEncoding.bit 5 x = true ∧ RegEncoding.toNat s x = 0 ∧
        RegEncoding.toNat c x = 0 ∧ RegEncoding.toNat y x = 0 := by
  dsimp only
  let x : qs.Basis := RegEncoding.writeNat (qubitReg 5) 1 RegEncoding.zero
  have bit (q : ℕ) : RegEncoding.bit q x = if q = 5 then true else false := by
    simpa only [RegEncoding.bit_zero, ite_true] using
      sf_bit_wq 5 q true (RegEncoding.zero : qs.Basis)
  refine ⟨⟨rfl, by decide, rfl, by decide⟩, fun _ _ => ⟨by decide, by decide⟩,
    x, by simp [bit], ?_, ?_, ?_⟩
  all_goals
    apply (sf_toNat_eq_zero_iff _ x).mpr
    intro q hq
    have hn : q ≠ 5 := by
      intro e
      subst q
      simp at hq
    simp [bit, hn]

end Shor.VE2.Native.EncodeY
