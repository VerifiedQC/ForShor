import ForShor.Lowering.Construct.MeasuredX
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Arith

/-!
# Constructions: the table-lookup (QROM) load/unload pair

The coherent table lookup `tgt ^= T(addr)` by **unary iteration** (Babbush, Gidney, Berry,
Wiebe, McClean, Paler, Fowler, Neven, arXiv:1805.03662, Fig. 5/7).

## The construction

`node (x :: rest) (m :: anc) tgt T c` is one node of the iteration: it splits the address on
its leading wire `x` under the incoming control `c`.

```
X x ; Toffoli c x m ; X x ;        -- m = c ∧ ¬x   (one AND)
  node rest anc tgt T m ;          -- the half of the table with x = 0
CNOT c m ;                         -- m = c ∧ x    (the sawtooth: no second AND)
  node rest anc tgt T' m ;         -- the half with x = 1, T' v = T (2 ^ |rest| + v)
Toffoli c x m                      -- m = 0 again  (the coherent uncompute)
```

A leaf (`node [] _ tgt T c`) fans `c` into the payload wires at the set bits of `T 0`.
`loadOps (x :: rest) anc tgt T` is the top node, whose control is its own leading address
wire, so the root costs no AND:
`X x ; node rest anc tgt T x ; X x ; node rest anc tgt T' x`.

The sawtooth (`CNOT c m` in place of a second AND) is what makes the cost one AND per node
instead of two, so a lookup over `a` address wires costs `2 ^ a - 2` ANDs: exactly the
internal nodes of the address tree below the root.

## What is proved

* **exact construction**: the gate list above, lowered by `Shor.AF.Quotient.toLow`;
* **exact cost**: `(loadOps addr anc tgt T).countP QOp.isTof = 2 ^ (|addr| + 1) - 4` — two
  Toffolis per internal node, compute and uncompute — so `2 ^ |addr| - 2` ANDs; the payload
  `CNOT`s are `2 ^ |addr| - 2` sawtooth flips plus one per set table bit (`load_cnot`);
  no rotation at all (`rotations_load`), so the construction is exact;
* **correctness** at `Quotient.run` level, hence at every `QSemantics` through `bits_runQ`:
  `tgt ^= T(address)`, the address wires unchanged, the AND ancillas clean on entry and exit;
* **unload**: the same circuit (`run_unload`: the lookup is its own inverse);
* **compatibility**: `classicalContract` / `honours_classicalContract` of `Construct/Basic.lean`,
  and a `LookupLowerer` whose `load` and `unload` are this circuit, with the billing and
  live-set side conditions of `iface_lookup` discharged.

Deviation from the brief's sketch: the AND ancillas are **clean borrows taken from the entry
live set**, not qubits allocated by `LowGate.zeroExtend` on an `ExtReg` reserve. The shared
layer costs lists whose wires are live (`honours_classicalContract`); an `ExtReg` allocation
would leave that fragment. The ancilla count is `|addr| - 1`, so a caller that prefers a
reserve adds that many qubits to it.
-/

namespace ForShor.Lowering.Construct.Lookup

open Shor Shor.AF.Quotient Shor.AF.Quotient.PQ1a ForShor.Lowering.Tree

/-! ## The gate list -/

/-- The payload wires of `tgt` at the set bits of the table word `m`. -/
def payloadTargets (tgt : List ℕ) (m : ℕ) : List ℕ :=
  (tgt.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst

/-- `tgt ^= m` as `X` gates: the classical specification of one table word. -/
def xfan (tgt : List ℕ) (m : ℕ) : List QOp := (payloadTargets tgt m).map QOp.x

/-- `tgt ^= m` controlled on `c`: the payload fan of one leaf. -/
def pfan (c : ℕ) (tgt : List ℕ) (m : ℕ) : List QOp := (payloadTargets tgt m).map (QOp.cnot c)

/-- One unary-iteration node (arXiv:1805.03662, Fig. 7), with the sawtooth `CNOT` between the
two halves, so the node spends one AND and uncomputes it coherently. -/
def node : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → ℕ → List QOp
  | [], _, tgt, T, c => pfan c tgt (T 0)
  | _ :: _, [], _, _, _ => []
  | x :: rest, m :: anc, tgt, T, c =>
      [QOp.x x, QOp.tof c x m, QOp.x x] ++ node rest anc tgt T m ++
        [QOp.cnot c m] ++ node rest anc tgt (fun v => T (2 ^ rest.length + v)) m ++
        [QOp.tof c x m]

/-- The lookup `tgt ^= T(addr)`. -/
def loadOps : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → List QOp
  | [], _, tgt, T => xfan tgt (T 0)
  | x :: rest, anc, tgt, T =>
      [QOp.x x] ++ node rest anc tgt T x ++ [QOp.x x] ++
        node rest anc tgt (fun v => T (2 ^ rest.length + v)) x

/-- The coherent unload is the load: the lookup is its own inverse. -/
def unloadOps (addr anc tgt : List ℕ) (T : ℕ → ℕ) : List QOp := loadOps addr anc tgt T

/-! ## The payload fan -/

theorem payloadTargets_sublist (tgt : List ℕ) (m : ℕ) :
    (payloadTargets tgt m).Sublist tgt := by
  have h : ((tgt.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst).Sublist
      ((tgt.zipIdx).map Prod.fst) := List.Sublist.map Prod.fst List.filter_sublist
  rwa [List.zipIdx_map_fst] at h

theorem payloadTargets_subset {tgt : List ℕ} {m p : ℕ} (hp : p ∈ payloadTargets tgt m) :
    p ∈ tgt := (payloadTargets_sublist tgt m).subset hp

theorem payloadTargets_nodup {tgt : List ℕ} (h : tgt.Nodup) (m : ℕ) :
    (payloadTargets tgt m).Nodup := h.sublist (payloadTargets_sublist tgt m)

/-! ## Exact cost -/

private theorem countP_map_false {α : Type} (p : QOp → Bool) (f : α → QOp) (l : List α)
    (h : ∀ a, p (f a) = false) : (l.map f).countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.countP_cons, h a, ih]

private theorem countP_map_true {α : Type} (p : QOp → Bool) (f : α → QOp) (l : List α)
    (h : ∀ a, p (f a) = true) : (l.map f).countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.countP_cons, h a, ih]

@[simp] theorem tof_pfan (c : ℕ) (tgt : List ℕ) (m : ℕ) :
    (pfan c tgt m).countP QOp.isTof = 0 :=
  countP_map_false _ _ _ (fun _ => rfl)

@[simp] theorem tof_xfan (tgt : List ℕ) (m : ℕ) : (xfan tgt m).countP QOp.isTof = 0 :=
  countP_map_false _ _ _ (fun _ => rfl)

@[simp] theorem cnot_pfan (c : ℕ) (tgt : List ℕ) (m : ℕ) :
    (pfan c tgt m).countP QOp.isCnot = (payloadTargets tgt m).length :=
  countP_map_true _ _ _ (fun _ => rfl)

@[simp] theorem cnot_xfan (tgt : List ℕ) (m : ℕ) : (xfan tgt m).countP QOp.isCnot = 0 :=
  countP_map_false _ _ _ (fun _ => rfl)

/-- **Exact Toffoli count of one node**: two per internal node of its address tree (one AND,
one coherent uncompute). -/
theorem node_toffoli : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    addr.length ≤ anc.length →
    (node addr anc tgt T c).countP QOp.isTof = 2 * (2 ^ addr.length - 1)
  | [], _, _, _, _, _ => by simp [node]
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: rest, m :: anc, tgt, T, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := node_toffoli rest anc tgt T m hle
      have h2 := node_toffoli rest anc tgt (fun v => T (2 ^ rest.length + v)) m hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      simp [node, List.countP_append, List.countP_cons, h1, h2, QOp.isTof]
      omega

/-- **Exact Toffoli count of the lookup**: `2 ^ (a + 1) - 4` over `a` address wires, two per
internal node of the address tree below the root. -/
theorem load_toffoli (addr anc tgt : List ℕ) (T : ℕ → ℕ) (h : addr.length ≤ anc.length + 1) :
    (loadOps addr anc tgt T).countP QOp.isTof = 2 ^ (addr.length + 1) - 4 := by
  match addr with
  | [] => simp [loadOps]
  | x :: rest =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := node_toffoli rest anc tgt T x hle
      have h2 := node_toffoli rest anc tgt (fun v => T (2 ^ rest.length + v)) x hle
      have hp : 2 ^ (rest.length + 1 + 1) = 4 * 2 ^ rest.length := by
        rw [pow_succ, pow_succ]; ring
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      simp [loadOps, List.countP_append, List.countP_cons, h1, h2, QOp.isTof]
      omega

/-- **Exact AND count**, in the convention where the uncompute is free (the measured form):
half the coherent Toffoli count, `2 ^ a - 2`. -/
theorem load_ands (addr anc tgt : List ℕ) (T : ℕ → ℕ) (h : addr.length ≤ anc.length + 1)
    (ha : addr ≠ []) :
    (loadOps addr anc tgt T).countP QOp.isTof = 2 * (2 ^ addr.length - 2) := by
  rw [load_toffoli addr anc tgt T h]
  match addr, ha with
  | x :: rest, _ =>
      have hp : 2 ^ (rest.length + 1 + 1) = 2 * 2 ^ (rest.length + 1) := by rw [pow_succ]; ring
      have hpos : 2 ≤ 2 ^ (rest.length + 1) := by
        have h2 : 2 ^ 1 ≤ 2 ^ (rest.length + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using h2
      omega

/-- The payload wires written over a whole table of `2 ^ j` words. -/
def payloadLen (tgt : List ℕ) (T : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((List.range (2 ^ j)).map (fun v => (payloadTargets tgt (T v)).length)).sum

theorem payloadLen_succ (tgt : List ℕ) (T : ℕ → ℕ) (j : ℕ) :
    payloadLen tgt T (j + 1) =
      payloadLen tgt T j + payloadLen tgt (fun v => T (2 ^ j + v)) j := by
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
  simp only [payloadLen, hp, List.range_add, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]

/-- **Exact payload `CNOT` count of one node**: the sawtooth flips plus one `CNOT` per set bit
of every table word the node covers. -/
theorem node_cnot : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    addr.length ≤ anc.length →
    (node addr anc tgt T c).countP QOp.isCnot =
      (2 ^ addr.length - 1) + payloadLen tgt T addr.length
  | [], _, tgt, T, c, _ => by simp [node, payloadLen]
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: rest, m :: anc, tgt, T, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := node_cnot rest anc tgt T m hle
      have h2 := node_cnot rest anc tgt (fun v => T (2 ^ rest.length + v)) m hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      rw [show (x :: rest).length = rest.length + 1 from rfl, payloadLen_succ]
      simp [node, List.countP_append, List.countP_cons, h1, h2, QOp.isCnot]
      omega

/-- **Exact payload `CNOT` count of the lookup.** -/
theorem load_cnot (addr anc tgt : List ℕ) (T : ℕ → ℕ) (h : addr.length ≤ anc.length + 1)
    (ha : addr ≠ []) :
    (loadOps addr anc tgt T).countP QOp.isCnot =
      2 * (2 ^ (addr.length - 1) - 1) + payloadLen tgt T addr.length := by
  match addr, ha with
  | x :: rest, _ =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := node_cnot rest anc tgt T x hle
      have h2 := node_cnot rest anc tgt (fun v => T (2 ^ rest.length + v)) x hle
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      rw [show (x :: rest).length = rest.length + 1 from rfl, payloadLen_succ]
      simp [loadOps, List.countP_append, List.countP_cons, h1, h2, QOp.isCnot]
      omega

/-- The lookup contains no rotation: its cost is exact, with no synthesis error. -/
theorem rotations_load (addr anc tgt : List ℕ) (T : ℕ → ℕ) :
    rotationAngles (toLow (loadOps addr anc tgt T)) = 0 :=
  ForShor.Lowering.Construct.rotationAngles_toLow _

/-! ## Classical action -/

/-- The address value on the address wires, the first wire the most significant. -/
def val : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | x :: rest, b => (if b x then 2 ^ rest.length else 0) + val rest b

theorem val_lt : ∀ (addr : List ℕ) (b : Model.ModelBasis), val addr b < 2 ^ addr.length
  | [], _ => by simp [val]
  | x :: rest, b => by
      have ih := val_lt rest b
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      simp only [val, List.length_cons]
      split <;> omega

theorem val_congr : ∀ (addr : List ℕ) (b b' : Model.ModelBasis),
    (∀ q ∈ addr, b q = b' q) → val addr b = val addr b'
  | [], _, _, _ => rfl
  | x :: rest, b, b', h => by
      rw [val, val, h x (by simp), val_congr rest b b' (fun q hq => h q (by simp [hq]))]

private theorem run_single (o : QOp) (b : Model.ModelBasis) : run [o] b = QOp.apply o b := rfl

private theorem apply_x_eq (t : ℕ) (b : Model.ModelBasis) (q : ℕ) :
    QOp.apply (QOp.x t) b q = if q = t then !b t else b q := by
  simp only [QOp.apply, Function.update_apply]

private theorem apply_cnot_eq {c t : ℕ} (hct : c ≠ t) (b : Model.ModelBasis) (q : ℕ) :
    QOp.apply (QOp.cnot c t) b q = if q = t then (b t ^^ b c) else b q := by
  simp only [QOp.apply, ite_eq_right hct, Function.update_apply]

private theorem apply_tof_eq {a c t : ℕ} (hd : ¬(a = c ∨ a = t ∨ c = t)) (b : Model.ModelBasis)
    (q : ℕ) : QOp.apply (QOp.tof a c t) b q = if q = t then (b t ^^ (b a && b c)) else b q := by
  simp only [QOp.apply, ite_eq_right hd, Function.update_apply]

/-- An `X` fan on distinct wires flips exactly those wires. -/
theorem run_xfan_bit : ∀ {ts : List ℕ}, ts.Nodup → ∀ (b : Model.ModelBasis) (q : ℕ),
    run (ts.map QOp.x) b q = (b q ^^ decide (q ∈ ts))
  | [], _, b, q => by simp [run]
  | t :: ts, hnd, b, q => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, sf_run_cons, run_xfan_bit hnd.2]
      by_cases hq : q = t
      · subst hq
        simp [QOp.apply, hnd.1]
      · simp [QOp.apply, Function.update_of_ne hq, hq]

theorem run_xfan_frame {ts : List ℕ} (hnd : ts.Nodup) (b : Model.ModelBasis) {q : ℕ}
    (hq : q ∉ ts) : run (ts.map QOp.x) b q = b q := by
  rw [run_xfan_bit hnd]; simp [hq]

theorem run_xfan_twice {ts : List ℕ} (hnd : ts.Nodup) (b : Model.ModelBasis) :
    run (ts.map QOp.x) (run (ts.map QOp.x) b) = b := by
  funext q
  rw [run_xfan_bit hnd, run_xfan_bit hnd]
  by_cases h : q ∈ ts <;> simp [h]

theorem run_xfan_update {ts : List ℕ} (hnd : ts.Nodup) {m : ℕ} (hm : m ∉ ts) (v : Bool)
    (b : Model.ModelBasis) :
    run (ts.map QOp.x) (Function.update b m v) = Function.update (run (ts.map QOp.x) b) m v := by
  funext q
  rw [run_xfan_bit hnd, Function.update_apply, Function.update_apply, run_xfan_bit hnd]
  by_cases h : q = m
  · subst h; simp [hm]
  · simp [h]

/-- A fan of `CNOT`s from `c` is the `X` fan when `c` is set, and the identity otherwise. -/
theorem run_pfan {c : ℕ} : ∀ (ts : List ℕ), c ∉ ts → ∀ b : Model.ModelBasis,
    run (ts.map (QOp.cnot c)) b = if b c then run (ts.map QOp.x) b else b
  | [], _, b => by simp [run]
  | t :: ts, hc, b => by
      have hct : c ≠ t := fun h => hc (by simp [h])
      have hc' : c ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
      rw [List.map_cons, sf_run_cons]
      by_cases h : b c = true
      · have hap : QOp.apply (QOp.cnot c t) b = Function.update b t (!b t) := by
          simp [QOp.apply, hct, h]
        rw [hap, run_pfan ts hc' _, Function.update_of_ne hct, ite_eq_left h, ite_eq_left h,
          List.map_cons, sf_run_cons]
        rfl
      · simp only [Bool.not_eq_true] at h
        have hap : QOp.apply (QOp.cnot c t) b = b := by
          simp [QOp.apply, hct, h]
        rw [hap, run_pfan ts hc' b, h]
        simp

/-- The wiring one node needs: the control is outside every register, the address, ancilla and
payload registers are pairwise disjoint, the ancillas are distinct and there is one per level. -/
structure Wiring (addr anc tgt : List ℕ) (c : ℕ) : Prop where
  cAddr : c ∉ addr
  cAnc : c ∉ anc
  cTgt : c ∉ tgt
  addrAnc : addr.Disjoint anc
  addrTgt : addr.Disjoint tgt
  ancTgt : anc.Disjoint tgt
  ancNodup : anc.Nodup
  len : addr.length ≤ anc.length

/-- The head block `X x ; Toffoli c x m ; X x` writes `c ∧ ¬x` on the clean wire `m` and
restores the address wire. -/
private theorem run_head {x m c : ℕ} (hcx : c ≠ x) (hcm : c ≠ m) (hxm : x ≠ m)
    (b : Model.ModelBasis) (hm : b m = false) :
    run [QOp.x x, QOp.tof c x m, QOp.x x] b = Function.update b m (b c && !b x) := by
  have hd : ¬ (c = x ∨ c = m ∨ x = m) := by tauto
  funext q
  simp only [run, List.foldl_cons, List.foldl_nil, QOp.apply, ite_eq_right hd, Function.update_apply]
  by_cases hqm : q = m <;> by_cases hqx : q = x <;> simp_all [Ne.symm]

/-- **Correctness of one node**: on the branch its control selects it XORs the table entry of
the remaining address wires into the payload register, and it leaves everything else — the
address wires and its AND ancillas — exactly as it found them. -/
theorem run_node : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    Wiring addr anc tgt c → tgt.Nodup → ∀ b : Model.ModelBasis, (∀ q ∈ anc, b q = false) →
      run (node addr anc tgt T c) b = if b c then run (xfan tgt (T (val addr b))) b else b
  | [], _, tgt, T, c, hw, _, b, _ => by
      have hc : c ∉ payloadTargets tgt (T 0) := fun h => hw.cTgt (payloadTargets_subset h)
      simpa [node, pfan, xfan, val] using run_pfan _ hc b
  | _ :: _, [], _, _, _, hw, _, _, _ => by have h := hw.len; simp at h
  | x :: rest, m :: anc, tgt, T, c, hw, htn, b, hanc => by
      have hcx : c ≠ x := fun h => hw.cAddr (by simp [h])
      have hcm : c ≠ m := fun h => hw.cAnc (by simp [h])
      have hxm : x ≠ m := fun h =>
        hw.addrAnc (show x ∈ x :: rest by simp) (show x ∈ m :: anc by simp [h])
      have hmrest : m ∉ rest := fun h =>
        hw.addrAnc (show m ∈ x :: rest by simp [h]) (show m ∈ m :: anc by simp)
      have hmtgt : m ∉ tgt := hw.ancTgt (show m ∈ m :: anc by simp)
      have hxtgt : x ∉ tgt := hw.addrTgt (show x ∈ x :: rest by simp)
      have hctgt : c ∉ tgt := hw.cTgt
      have hbm : b m = false := hanc m (by simp)
      have hmanc : m ∉ anc := (List.nodup_cons.1 hw.ancNodup).1
      have hwsub : Wiring rest anc tgt m :=
        { cAddr := hmrest
          cAnc := hmanc
          cTgt := hmtgt
          addrAnc := fun q hq hq' =>
            hw.addrAnc (show q ∈ x :: rest by simp [hq]) (show q ∈ m :: anc by simp [hq'])
          addrTgt := fun q hq => hw.addrTgt (show q ∈ x :: rest by simp [hq])
          ancTgt := fun q hq => hw.ancTgt (show q ∈ m :: anc by simp [hq])
          ancNodup := (List.nodup_cons.1 hw.ancNodup).2
          len := by have h := hw.len; simpa using h }
      have hsplit : node (x :: rest) (m :: anc) tgt T c =
          [QOp.x x, QOp.tof c x m, QOp.x x] ++ (node rest anc tgt T m ++
            ([QOp.cnot c m] ++ (node rest anc tgt (fun v => T (2 ^ rest.length + v)) m ++
              [QOp.tof c x m]))) := by
        simp [node, List.append_assoc]
      set T' : ℕ → ℕ := fun v => T (2 ^ rest.length + v) with hT'
      set S := payloadTargets tgt (T (val rest b)) with hS
      set S' := payloadTargets tgt (T' (val rest b)) with hS'
      have hSnd : S.Nodup := payloadTargets_nodup htn _
      have hS'nd : S'.Nodup := payloadTargets_nodup htn _
      have hmS : m ∉ S := fun h => hmtgt (payloadTargets_subset h)
      have hmS' : m ∉ S' := fun h => hmtgt (payloadTargets_subset h)
      have hdeg : ¬ (c = x ∨ c = m ∨ x = m) := by tauto
      rw [hsplit, sf_run_append, run_head hcx hcm hxm b hbm, sf_run_append, sf_run_append,
        sf_run_append]
      set b3 := Function.update b m (b c && !b x) with hb3
      have hb3q : ∀ q, q ≠ m → b3 q = b q := fun q hq => Function.update_of_ne hq _ _
      have hb3m : b3 m = (b c && !b x) := Function.update_self _ _ _
      have hb3anc : ∀ q ∈ anc, b3 q = false := by
        intro q hq
        have hqm : q ≠ m := fun h => hmanc (h ▸ hq)
        rw [hb3q q hqm]; exact hanc q (by simp [hq])
      have hvalrest : val rest b3 = val rest b :=
        val_congr rest b3 b (fun q hq => hb3q q (fun h => hmrest (h ▸ hq)))
      have hleft := run_node rest anc tgt T m hwsub htn b3 hb3anc
      rw [hvalrest] at hleft
      by_cases hc : b c = true
      · by_cases hx : b x = true
        · have hb3m' : b3 m = false := by simp [hb3m, hc, hx]
          have hb3b : b3 = b := by
            funext q
            by_cases hq : q = m
            · subst hq; rw [hb3m', hbm]
            · exact hb3q q hq
          rw [hleft, ite_eq_right (by simp [hb3m']), hb3b]
          have hflip : run [QOp.cnot c m] b = Function.update b m true := by
            funext q
            rw [run_single, apply_cnot_eq hcm, Function.update_apply]
            by_cases hq : q = m
            · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, hbm, hc]; rfl
            · rw [ite_eq_right hq, ite_eq_right hq]
          rw [hflip]
          set b5 := Function.update b m true with hb5
          have hb5q : ∀ q, q ≠ m → b5 q = b q := fun q hq => Function.update_of_ne hq _ _
          have hb5m : b5 m = true := Function.update_self _ _ _
          have hb5anc : ∀ q ∈ anc, b5 q = false := by
            intro q hq
            have hqm : q ≠ m := fun h => hmanc (h ▸ hq)
            rw [hb5q q hqm]; exact hanc q (by simp [hq])
          have hvalrest5 : val rest b5 = val rest b :=
            val_congr rest b5 b (fun q hq => hb5q q (fun h => hmrest (h ▸ hq)))
          have hright := run_node rest anc tgt T' m hwsub htn b5 hb5anc
          rw [hvalrest5, ite_eq_left (by simp [hb5m])] at hright
          rw [hright]
          have hxfan : run (xfan tgt (T' (val rest b))) b5 =
              Function.update (run (S'.map QOp.x) b) m true := by
            rw [hb5, xfan, ← hS', run_xfan_update hS'nd hmS']
          rw [hxfan]
          set b6 := Function.update (run (S'.map QOp.x) b) m true with hb6
          have hb6c : b6 c = b c := by
            rw [hb6, Function.update_of_ne hcm,
              run_xfan_frame hS'nd _ (fun h => hctgt (payloadTargets_subset h))]
          have hb6x : b6 x = b x := by
            rw [hb6, Function.update_of_ne hxm,
              run_xfan_frame hS'nd _ (fun h => hxtgt (payloadTargets_subset h))]
          have hb6m : b6 m = true := Function.update_self _ _ _
          have hS'm : run (S'.map QOp.x) b m = false := by
            rw [run_xfan_frame hS'nd _ hmS']; exact hbm
          have hunc : run [QOp.tof c x m] b6 = run (S'.map QOp.x) b := by
            funext q
            rw [run_single, apply_tof_eq hdeg]
            by_cases hq : q = m
            · subst hq; rw [ite_eq_left rfl, hb6m, hb6c, hb6x, hc, hx, hS'm]; rfl
            · rw [ite_eq_right hq, hb6, Function.update_of_ne hq]
          rw [hunc, ite_eq_left hc]
          have hval : val (x :: rest) b = 2 ^ rest.length + val rest b := by simp [val, hx]
          rw [hval]
          simp [xfan, hS', hT']
        · simp only [Bool.not_eq_true] at hx
          have hb3m' : b3 m = true := by simp [hb3m, hc, hx]
          rw [hleft, ite_eq_left (by simp [hb3m'])]
          have hxfan : run (xfan tgt (T (val rest b))) b3 =
              Function.update (run (S.map QOp.x) b) m true := by
            rw [hb3, xfan, ← hS, run_xfan_update hSnd hmS]
            simp [hc, hx]
          rw [hxfan]
          set b4 := Function.update (run (S.map QOp.x) b) m true with hb4
          have hb4c : b4 c = b c := by
            rw [hb4, Function.update_of_ne hcm,
              run_xfan_frame hSnd _ (fun h => hctgt (payloadTargets_subset h))]
          have hb4x : b4 x = b x := by
            rw [hb4, Function.update_of_ne hxm,
              run_xfan_frame hSnd _ (fun h => hxtgt (payloadTargets_subset h))]
          have hb4m : b4 m = true := Function.update_self _ _ _
          have hb4anc : ∀ q ∈ anc, b4 q = false := by
            intro q hq
            have hqm : q ≠ m := fun h => hmanc (h ▸ hq)
            have hqS : q ∉ S := fun h =>
              hw.ancTgt (show q ∈ m :: anc by simp [hq]) (payloadTargets_subset h)
            rw [hb4, Function.update_of_ne hqm, run_xfan_frame hSnd _ hqS]
            exact hanc q (by simp [hq])
          have hflip : run [QOp.cnot c m] b4 = Function.update b4 m false := by
            funext q
            rw [run_single, apply_cnot_eq hcm, Function.update_apply]
            by_cases hq : q = m
            · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, hb4m, hb4c, hc]; rfl
            · rw [ite_eq_right hq, ite_eq_right hq]
          rw [hflip]
          set b5 := Function.update b4 m false with hb5
          have hb5q : ∀ q, q ≠ m → b5 q = b4 q := fun q hq => Function.update_of_ne hq _ _
          have hb5m : b5 m = false := Function.update_self _ _ _
          have hb5anc : ∀ q ∈ anc, b5 q = false := by
            intro q hq
            have hqm : q ≠ m := fun h => hmanc (h ▸ hq)
            rw [hb5q q hqm]; exact hb4anc q hq
          have hright := run_node rest anc tgt T' m hwsub htn b5 hb5anc
          rw [ite_eq_right (by simp [hb5m])] at hright
          rw [hright]
          have hb5c : b5 c = b c := by rw [hb5q c hcm, hb4c]
          have hb5x : b5 x = b x := by rw [hb5q x hxm, hb4x]
          have hunc : run [QOp.tof c x m] b5 = b5 := by
            funext q
            rw [run_single, apply_tof_eq hdeg]
            by_cases hq : q = m
            · subst hq; rw [ite_eq_left rfl, hb5c, hb5x, hx, hb5m]; simp
            · rw [ite_eq_right hq]
          rw [hunc, ite_eq_left hc]
          have hval : val (x :: rest) b = val rest b := by simp [val, hx]
          rw [hval]
          have hb5eq : b5 = run (S.map QOp.x) b := by
            rw [hb5, hb4, Function.update_idem]
            have h0 : (run (S.map QOp.x) b) m = false := by
              rw [run_xfan_frame hSnd _ hmS]; exact hbm
            rw [← h0, Function.update_eq_self]
          rw [hb5eq]
          simp [xfan, hS]
      · simp only [Bool.not_eq_true] at hc
        have hb3m' : b3 m = false := by simp [hb3m, hc]
        have hb3b : b3 = b := by
          funext q
          by_cases hq : q = m
          · subst hq; rw [hb3m', hbm]
          · exact hb3q q hq
        rw [hleft, ite_eq_right (by simp [hb3m']), hb3b]
        have hflip : run [QOp.cnot c m] b = b := by
          funext q
          rw [run_single, apply_cnot_eq hcm]
          by_cases hq : q = m
          · subst hq; rw [ite_eq_left rfl, hc]; simp
          · rw [ite_eq_right hq]
        rw [hflip]
        have hright := run_node rest anc tgt T' m hwsub htn b (fun q hq => hanc q (by simp [hq]))
        rw [ite_eq_right (by simp [hbm])] at hright
        rw [hright]
        have hunc : run [QOp.tof c x m] b = b := by
          funext q
          rw [run_single, apply_tof_eq hdeg]
          by_cases hq : q = m
          · subst hq; rw [ite_eq_left rfl, hc]; simp
          · rw [ite_eq_right hq]
        rw [hunc, ite_eq_right (by simp [hc])]

/-! ### The lookup -/

/-- The wiring of a whole lookup: distinct address wires, disjoint registers, one AND ancilla
per level below the root. -/
structure LoadWiring (addr anc tgt : List ℕ) : Prop where
  addrNodup : addr.Nodup
  tgtNodup : tgt.Nodup
  addrAnc : addr.Disjoint anc
  addrTgt : addr.Disjoint tgt
  ancTgt : anc.Disjoint tgt
  ancNodup : anc.Nodup
  len : addr.length ≤ anc.length + 1

/-- **Correctness of the lookup, classically**: it XORs the table entry of the address into the
payload register, leaves the address wires alone and returns the AND ancillas clean. -/
theorem run_loadOps (addr anc tgt : List ℕ) (T : ℕ → ℕ) (hw : LoadWiring addr anc tgt)
    (b : Model.ModelBasis) (hanc : ∀ q ∈ anc, b q = false) :
    run (loadOps addr anc tgt T) b = run (xfan tgt (T (val addr b))) b := by
  match addr, hw with
  | [], _ => simp [loadOps, val]
  | x :: rest, hw =>
      have hxrest : x ∉ rest := (List.nodup_cons.1 hw.addrNodup).1
      have hxanc : x ∉ anc := hw.addrAnc (show x ∈ x :: rest by simp)
      have hxtgt : x ∉ tgt := hw.addrTgt (show x ∈ x :: rest by simp)
      have hwsub : Wiring rest anc tgt x :=
        { cAddr := hxrest
          cAnc := hxanc
          cTgt := hxtgt
          addrAnc := fun q hq hq' => hw.addrAnc (show q ∈ x :: rest by simp [hq]) hq'
          addrTgt := fun q hq => hw.addrTgt (show q ∈ x :: rest by simp [hq])
          ancTgt := hw.ancTgt
          ancNodup := hw.ancNodup
          len := by have h := hw.len; simpa using h }
      set T' : ℕ → ℕ := fun v => T (2 ^ rest.length + v) with hT'
      have hsplit : loadOps (x :: rest) anc tgt T =
          [QOp.x x] ++ (node rest anc tgt T x ++ ([QOp.x x] ++ node rest anc tgt T' x)) := by
        simp [loadOps, List.append_assoc, hT']
      rw [hsplit, sf_run_append, sf_run_append, sf_run_append]
      have hb1 : run [QOp.x x] b = Function.update b x (!b x) := rfl
      rw [hb1]
      set b1 := Function.update b x (!b x) with hb1d
      have hb1q : ∀ q, q ≠ x → b1 q = b q := fun q hq => Function.update_of_ne hq _ _
      have hb1x : b1 x = !b x := Function.update_self _ _ _
      have hb1anc : ∀ q ∈ anc, b1 q = false := fun q hq =>
        (hb1q q (fun h => hxanc (h ▸ hq))).trans (hanc q hq)
      have hvalrest1 : val rest b1 = val rest b :=
        val_congr rest b1 b (fun q hq => hb1q q (fun h => hxrest (h ▸ hq)))
      have hleft := run_node rest anc tgt T x hwsub hw.tgtNodup b1 hb1anc
      rw [hvalrest1] at hleft
      set S := payloadTargets tgt (T (val rest b)) with hS
      have hSnd : S.Nodup := payloadTargets_nodup hw.tgtNodup _
      have hxS : x ∉ S := fun h => hxtgt (payloadTargets_subset h)
      by_cases hx : b x = true
      · have hb1x' : b1 x = false := by simp [hb1x, hx]
        rw [hleft, ite_eq_right (by simp [hb1x'])]
        have hb2 : run [QOp.x x] b1 = b := by
          funext q
          rw [run_single, apply_x_eq]
          by_cases hq : q = x
          · subst hq; rw [ite_eq_left rfl, hb1x, hx]; rfl
          · rw [ite_eq_right hq, hb1q q hq]
        rw [hb2]
        have hright := run_node rest anc tgt T' x hwsub hw.tgtNodup b hanc
        rw [ite_eq_left hx] at hright
        rw [hright]
        have hval : val (x :: rest) b = 2 ^ rest.length + val rest b := by simp [val, hx]
        rw [hval]
      · simp only [Bool.not_eq_true] at hx
        have hb1x' : b1 x = true := by simp [hb1x, hx]
        rw [hleft, ite_eq_left (by simp [hb1x'])]
        have hfan : run (xfan tgt (T (val rest b))) b1 =
            Function.update (run (S.map QOp.x) b) x (!b x) := by
          rw [hb1d, xfan, ← hS, run_xfan_update hSnd hxS]
        rw [hfan]
        set b4 := Function.update (run (S.map QOp.x) b) x (!b x) with hb4
        have hb4x : b4 x = !b x := Function.update_self _ _ _
        have hb2 : run [QOp.x x] b4 = run (S.map QOp.x) b := by
          funext q
          rw [run_single, apply_x_eq]
          by_cases hq : q = x
          · subst hq
            have hfr : (run (S.map QOp.x) b) q = b q := run_xfan_frame hSnd _ hxS
            rw [ite_eq_left rfl, hb4x, hfr, hx]; rfl
          · rw [ite_eq_right hq, hb4, Function.update_of_ne hq]
        rw [hb2]
        set b5 := run (S.map QOp.x) b with hb5
        have hb5x : b5 x = b x := run_xfan_frame hSnd _ hxS
        have hb5anc : ∀ q ∈ anc, b5 q = false := by
          intro q hq
          have hqS : q ∉ S := fun h => (hw.ancTgt hq) (payloadTargets_subset h)
          rw [hb5, run_xfan_frame hSnd _ hqS]; exact hanc q hq
        have hright := run_node rest anc tgt T' x hwsub hw.tgtNodup b5 hb5anc
        rw [ite_eq_right (by simp [hb5x, hx])] at hright
        rw [hright]
        have hval : val (x :: rest) b = val rest b := by simp [val, hx]
        rw [hval, hb5, xfan, hS]

/-- **The coherent unload is the load**: running the lookup twice is the identity. -/
theorem run_unload (addr anc tgt : List ℕ) (T : ℕ → ℕ) (hw : LoadWiring addr anc tgt)
    (b : Model.ModelBasis) (hanc : ∀ q ∈ anc, b q = false) :
    run (unloadOps addr anc tgt T) (run (loadOps addr anc tgt T) b) = b := by
  have hSnd : (payloadTargets tgt (T (val addr b))).Nodup :=
    payloadTargets_nodup hw.tgtNodup _
  have h1 := run_loadOps addr anc tgt T hw b hanc
  set b' := run (xfan tgt (T (val addr b))) b with hb'
  have hancb' : ∀ q ∈ anc, b' q = false := by
    intro q hq
    have hqS : q ∉ payloadTargets tgt (T (val addr b)) := fun h =>
      (hw.ancTgt hq) (payloadTargets_subset h)
    rw [hb', xfan, run_xfan_frame hSnd _ hqS]
    exact hanc q hq
  have hvalb' : val addr b' = val addr b := by
    refine val_congr addr b' b (fun q hq => ?_)
    have hqS : q ∉ payloadTargets tgt (T (val addr b)) := fun h =>
      (hw.addrTgt hq) (payloadTargets_subset h)
    rw [hb', xfan, run_xfan_frame hSnd _ hqS]
  rw [unloadOps, h1, run_loadOps addr anc tgt T hw b' hancb', hvalb', hb', xfan]
  exact run_xfan_twice hSnd b

/-! ## At every semantics -/

section Semantics

open ForShor.Lowering.Construct

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- **The lookup on a basis ket, at every `QSemantics`**: the payload register is XORed with
the table entry of the address, and nothing else changes. -/
theorem evalL_load_ket (addr anc tgt : List ℕ) (T : ℕ → ℕ) (hw : LoadWiring addr anc tgt)
    (β : qs.Basis) (hanc : ∀ q ∈ anc, RegEncoding.bit q β = false) :
    LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β) =
      qs.ket (runQ (xfan tgt (T (val addr (bits β)))) β) := by
  rw [evalL_toLow_ket]
  congr 1
  refine eq_of_bits_eq ?_
  rw [bits_runQ, bits_runQ]
  exact run_loadOps addr anc tgt T hw (bits β) hanc

/-- **The pair cancels at every `QSemantics`.** -/
theorem evalL_unload_load_ket (addr anc tgt : List ℕ) (T : ℕ → ℕ)
    (hw : LoadWiring addr anc tgt) (β : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q β = false) :
    LowerGateClass.evalL (toLow (unloadOps addr anc tgt T))
        (LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β)) = qs.ket β := by
  rw [evalL_toLow_ket, evalL_toLow_ket]
  congr 1
  refine eq_of_bits_eq ?_
  rw [bits_runQ, bits_runQ]
  exact run_unload addr anc tgt T hw (bits β) hanc

end Semantics


/-! ## The wires, the contract and the `LookupLowerer` -/

open ForShor.Lowering.Construct in
private theorem wiresOf_subset_of (ops : List QOp) (W : Finset ℕ)
    (h : ∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ W) : wiresOf ops ⊆ W := by
  intro p hp
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hp
  obtain ⟨o, ho, hq⟩ := hp
  exact h o ho p hq

private theorem pfan_wires {c : ℕ} {tgt : List ℕ} {m : ℕ} {W : Finset ℕ} (hc : c ∈ W)
    (hT : ∀ q ∈ tgt, q ∈ W) : ∀ o ∈ pfan c tgt m, ∀ q ∈ o.wires, q ∈ W := by
  intro o ho q hq
  simp only [pfan, List.mem_map] at ho
  obtain ⟨p, hp, rfl⟩ := ho
  have hpW : p ∈ W := hT p (payloadTargets_subset hp)
  simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hc
  · exact hpW

private theorem xfan_wires {tgt : List ℕ} {m : ℕ} {W : Finset ℕ}
    (hT : ∀ q ∈ tgt, q ∈ W) : ∀ o ∈ xfan tgt m, ∀ q ∈ o.wires, q ∈ W := by
  intro o ho q hq
  simp only [xfan, List.mem_map] at ho
  obtain ⟨p, hp, rfl⟩ := ho
  simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact hT _ (payloadTargets_subset hp)

theorem node_wires : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ) (W : Finset ℕ),
    c ∈ W → (∀ q ∈ addr, q ∈ W) → (∀ q ∈ anc, q ∈ W) → (∀ q ∈ tgt, q ∈ W) →
    ∀ o ∈ node addr anc tgt T c, ∀ q ∈ o.wires, q ∈ W
  | [], _, tgt, T, c, W, hc, _, _, hT => by simpa [node] using pfan_wires hc hT
  | _ :: _, [], _, _, _, _, _, _, _, _ => by simp [node]
  | x :: rest, m :: anc, tgt, T, c, W, hc, hA, hN, hT => by
      have hxW : x ∈ W := hA x (by simp)
      have hmW : m ∈ W := hN m (by simp)
      have hrec := fun (T' : ℕ → ℕ) =>
        node_wires rest anc tgt T' m W hmW (fun q hq => hA q (by simp [hq]))
          (fun q hq => hN q (by simp [hq])) hT
      intro o ho q hq
      simp only [node, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with ((((rfl | rfl | rfl) | ho) | rfl) | ho) | rfl
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact hxW
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hc
        · exact hxW
        · exact hmW
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact hxW
      · exact hrec T o ho q hq
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hc
        · exact hmW
      · exact hrec _ o ho q hq
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hc
        · exact hxW
        · exact hmW

open ForShor.Lowering.Construct in
/-- Every wire of the lookup lies in the live set it is run from. -/
theorem loadOps_wires : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ),
    (∀ q ∈ addr, q ∈ L) → (∀ q ∈ anc, q ∈ L) → (∀ q ∈ tgt, q ∈ L) →
    wiresOf (loadOps addr anc tgt T) ⊆ L
  | [], _, tgt, T, L, _, _, hT => by
      refine wiresOf_subset_of _ _ ?_
      simpa [loadOps] using xfan_wires (m := T 0) hT
  | x :: rest, anc, tgt, T, L, hA, hN, hT => by
      refine wiresOf_subset_of _ _ ?_
      have hxL : x ∈ L := hA x (by simp)
      have hrec := fun (T' : ℕ → ℕ) =>
        node_wires rest anc tgt T' x L hxL (fun q hq => hA q (by simp [hq])) hN hT
      intro o ho q hq
      simp only [loadOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with ((rfl | ho) | rfl) | ho
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact hxL
      · exact hrec T o ho q hq
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact hxL
      · exact hrec _ o ho q hq

open ForShor.Lowering.Construct in
/-- The node contract of the lookup: the classical contract of its gate list, run from the live
set `L` (address, payload and the AND ancillas are all live, the ancillas as clean borrows). -/
def loadContract (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ) :
    CoreContract :=
  classicalContract E (loadOps addr anc tgt T) L

open ForShor.Lowering.Construct in
/-- **The validator obligation of the lookup**: exact cost, exact peak, clean, coherent,
adjointable, well formed. -/
theorem honours_loadContract (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L)
    (hE : E.errSound [] (.unitary (toLow (loadOps addr anc tgt T)))) :
    Honours E (loadContract E addr anc tgt T L) :=
  honours_classicalContract E _ L (loadOps_wires addr anc tgt T L hA hN hT) hE

open ForShor.Lowering.Construct in
/-- **Exact peak**: the live set it is entered with, the AND ancillas included. -/
theorem loadContract_peak (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L) :
    (loadContract E addr anc tgt T L).cost.peakQubits = L.card :=
  classicalContract_peak E _ L (loadOps_wires addr anc tgt T L hA hN hT)

/-- **Exact Toffolis of the contract.** -/
theorem loadContract_toffoli (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (h : addr.length ≤ anc.length + 1) :
    (loadContract E addr anc tgt T L).toffoli = 2 ^ (addr.length + 1) - 4 :=
  load_toffoli addr anc tgt T h

/-- The lookup provider of the coherent pair: load and unload are the same circuit, and the
pair is billed for twice the circuit's Toffolis and no error item. -/
def lookupLowerer (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ) :
    LookupLowerer where
  load := .unitary (toLow (loadOps addr anc tgt T))
  unload := .unitary (toLow (unloadOps addr anc tgt T))
  live := L
  tExact := 2 * (E.tOfToffoli * (((loadOps addr anc tgt T).countP QOp.isTof : ℕ) : ℚ))
  toffoli := 2 * ((loadOps addr anc tgt T).countP QOp.isTof)
  err := []

open ForShor.Lowering.Construct in
/-- **The provider's load and unload are exactly costed**, at the cost the contract claims. -/
theorem lookupLowerer_sat (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L)
    (hE : E.errSound [] (.unitary (toLow (loadOps addr anc tgt T)))) :
    Sat E L (loadContract E addr anc tgt T L).cost (lookupLowerer E addr anc tgt T L).load ∧
      Sat E L (loadContract E addr anc tgt T L).cost
        (lookupLowerer E addr anc tgt T L).unload :=
  ⟨(honours_loadContract E addr anc tgt T L hA hN hT hE).cost_exact,
    (honours_loadContract E addr anc tgt T L hA hN hT hE).cost_exact⟩

open ForShor.Lowering.Construct in
/-- **The provider's bill is the sum of the two halves** (`iface_lookup`'s `hbill`). The
provider's fields are the counts of its own gate list, so this holds for every input, with no
side condition on the wiring. -/
theorem lookupLowerer_bill (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ) :
    (loadContract E addr anc tgt T L).cost.toffoli +
        (loadContract E addr anc tgt T L).cost.toffoli =
      (lookupLowerer E addr anc tgt T L).toffoli ∧
    (loadContract E addr anc tgt T L).cost.tExact +
        (loadContract E addr anc tgt T L).cost.tExact =
      (lookupLowerer E addr anc tgt T L).tExact ∧
    (loadContract E addr anc tgt T L).cost.errorItems ++
        (loadContract E addr anc tgt T L).cost.errorItems =
      (lookupLowerer E addr anc tgt T L).err := by
  refine ⟨?_, ?_, rfl⟩
  · show (loadOps addr anc tgt T).countP QOp.isTof + (loadOps addr anc tgt T).countP QOp.isTof =
      2 * (loadOps addr anc tgt T).countP QOp.isTof
    omega
  · show E.tOfToffoli * ((loadOps addr anc tgt T).countP QOp.isTof : ℚ) +
      E.tOfToffoli * ((loadOps addr anc tgt T).countP QOp.isTof : ℚ) =
      2 * (E.tOfToffoli * ((loadOps addr anc tgt T).countP QOp.isTof : ℚ))
    ring

/-- **The provider's Toffoli field in closed form**, under the wiring hypothesis: the count of
the gate list is `2 ^ (a + 1) - 4` per half. -/
theorem lookupLowerer_toffoli (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (h : addr.length ≤ anc.length + 1) :
    (lookupLowerer E addr anc tgt T L).toffoli = 2 * (2 ^ (addr.length + 1) - 4) := by
  show 2 * (loadOps addr anc tgt T).countP QOp.isTof = _
  rw [load_toffoli addr anc tgt T h]

/-- **The provider's exact-T field in closed form**, under the same hypothesis. -/
theorem lookupLowerer_tExact (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (h : addr.length ≤ anc.length + 1) :
    (lookupLowerer E addr anc tgt T L).tExact =
      2 * (E.tOfToffoli * ((2 ^ (addr.length + 1) - 4 : ℕ) : ℚ)) := by
  show 2 * (E.tOfToffoli * (((loadOps addr anc tgt T).countP QOp.isTof : ℕ) : ℚ)) = _
  rw [load_toffoli addr anc tgt T h]

open ForShor.Lowering.Construct in
/-- **The load leaves the live set it was entered with.** -/
theorem lookupLowerer_after_load (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L) :
    MLowGate.after (lookupLowerer E addr anc tgt T L).load L = L :=
  after_toLow_of_subset _ L (loadOps_wires addr anc tgt T L hA hN hT)

open ForShor.Lowering.Construct in
/-- **`iface_lookup`'s `hcancel`**: over a site that is itself live-neutral, the whole
load/site/unload sandwich leaves the provider's live set exactly as it found it. -/
theorem lookupLowerer_after (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (site : MLowGate) (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L)
    (hsite : MLowGate.after site L = L) :
    MLowGate.after (.seq (lookupLowerer E addr anc tgt T L).load
        (.seq site (lookupLowerer E addr anc tgt T L).unload))
      (lookupLowerer E addr anc tgt T L).live = (lookupLowerer E addr anc tgt T L).live := by
  have h : MLowGate.after (.unitary (toLow (loadOps addr anc tgt T))) L = L :=
    after_toLow_of_subset _ L (loadOps_wires addr anc tgt T L hA hN hT)
  show MLowGate.after (.unitary (toLow (loadOps addr anc tgt T)))
      (MLowGate.after site (MLowGate.after (.unitary (toLow (loadOps addr anc tgt T))) L)) = L
  rw [h, hsite, h]

open ForShor.Lowering.Construct in
/-- **`iface_lookup`'s `hunload`** at the same site: the unload is costed by the same contract,
run from the live set the load and the site both returned. -/
theorem lookupLowerer_unload_sat (E : CostEnv) (addr anc tgt : List ℕ) (T : ℕ → ℕ)
    (L : Finset ℕ) (site : MLowGate) (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L)
    (hT : ∀ q ∈ tgt, q ∈ L) (hsite : MLowGate.after site L = L)
    (hE : E.errSound [] (.unitary (toLow (loadOps addr anc tgt T)))) :
    Sat E (MLowGate.after site (MLowGate.after (lookupLowerer E addr anc tgt T L).load L))
      (loadContract E addr anc tgt T L).cost (lookupLowerer E addr anc tgt T L).unload := by
  have h : MLowGate.after (.unitary (toLow (loadOps addr anc tgt T))) L = L :=
    after_toLow_of_subset _ L (loadOps_wires addr anc tgt T L hA hN hT)
  show Sat E (MLowGate.after site (MLowGate.after
    (.unitary (toLow (loadOps addr anc tgt T))) L)) _ _
  rw [h, hsite]
  exact (lookupLowerer_sat E addr anc tgt T L hA hN hT hE).2

/-! ### Cross-checks against the reference numbers -/

set_option maxRecDepth 100000 in
example : (loadOps [0, 1] [10] [20, 21] (fun v => v)).countP QOp.isTof = 4 := by decide

set_option maxRecDepth 100000 in
example : (loadOps [0, 1, 2] [10, 11] [20, 21] (fun v => v)).countP QOp.isTof = 12 := by decide

set_option maxRecDepth 100000 in
example : (loadOps [0, 1, 2, 3] [10, 11, 12] [20, 21] (fun v => v)).countP QOp.isTof = 28 := by
  decide

set_option maxRecDepth 400000 in
example :
    (loadOps [0, 1, 2, 3, 4] [10, 11, 12, 13] [20, 21] (fun v => v)).countP QOp.isTof = 60 := by
  decide


/-! ## The measured form

The same unary iteration, with Gidney's measured AND uncompute (arXiv:1709.06648, Fig. 3) in
place of the second Toffoli of each node: the AND wire is rotated into the X basis, measured
and reset, and a `CZ` on the two controls repairs the phase on the branch whose outcome is
`1`. That correction reads only the LAST outcome, so it is the `condOnLast` shape of
`Construct/MeasuredX.lean`, over the library's existing extended language
`Shor.VE2.MLowGateX`. The ANDs are then `2 ^ a - 2` and the uncompute is free; the number of
measurements is `2 ^ a - 2`.
-/

open Shor.VE2 ForShor.Lowering.Construct.X in
/-- `CZ` as a `LowGate`: Clifford, so no Toffoli and no rotation. -/
def czLow (c t : ℕ) : LowGate := .seq (.H t) (.seq (.CNOT c t) (.H t))

open Shor.VE2 ForShor.Lowering.Construct.X in
/-- Gidney's measured AND uncompute (arXiv:1709.06648, Fig. 3): `H`, a measure-and-reset, and
a `CZ` on the two controls iff the outcome is `1`. -/
def unAnd (c x m : ℕ) : MLowGateX :=
  .seq (.unitary (.H m)) (.seq (.measureReset m) (condOnLast (czLow c x)))

open Shor.VE2 in
/-- One measured unary-iteration node: the AND is a Toffoli onto a clean wire, its uncompute
is the measured one. -/
def nodeX : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → ℕ → MLowGateX
  | [], _, tgt, T, c => .unitary (toLow (pfan c tgt (T 0)))
  | _ :: _, [], _, _, _ => .unitary .id
  | x :: rest, m :: anc, tgt, T, c =>
      .seq (.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
        (.seq (nodeX rest anc tgt T m)
          (.seq (.unitary (toLow [QOp.cnot c m]))
            (.seq (nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) m) (unAnd c x m))))

open Shor.VE2 in
/-- The measured lookup. -/
def loadXOps : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → MLowGateX
  | [], _, tgt, T => .unitary (toLow (xfan tgt (T 0)))
  | x :: rest, anc, tgt, T =>
      .seq (.unitary (toLow [QOp.x x]))
        (.seq (nodeX rest anc tgt T x)
          (.seq (.unitary (toLow [QOp.x x]))
            (nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) x)))

section MeasuredCost

open Shor.VE2 ForShor.Lowering.Construct ForShor.Lowering.Construct.X

variable (m : NegationMethod)

theorem toffoliCountX_unitary (g : LowGate) :
    toffoliCountX m (.unitary g) = toffoliCount m (.unitary g) := rfl

theorem toffoliCountX_seq (a b : MLowGateX) :
    toffoliCountX m (.seq a b) = toffoliCountX m a + toffoliCountX m b := rfl

@[simp] theorem toffoliCountX_unAnd (c x q : ℕ) : toffoliCountX m (unAnd c x q) = 0 := by
  simp [unAnd, toffoliCountX, resourcesX, condOnLast, czLow, LowGate.resources,
    GateResources.seq]

@[simp] theorem measCount_unAnd (c x q : ℕ) : measCount (unAnd c x q) = 1 := rfl

@[simp] theorem rotationAnglesX_unAnd (c x q : ℕ) : rotationAnglesX (unAnd c x q) = 0 := by
  simp [unAnd, rotationAnglesX, czLow, rotationAngles]

/-- **Exact AND count of a measured node**: one per internal node, and the uncompute is free. -/
theorem nodeX_toffoli : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    addr.length ≤ anc.length → toffoliCountX m (nodeX addr anc tgt T c) = 2 ^ addr.length - 1
  | [], _, tgt, T, c, _ => by
      rw [nodeX, toffoliCountX_unitary, toffoliCount_toLow, tof_pfan]
      simp
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: rest, q :: anc, tgt, T, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := nodeX_toffoli rest anc tgt T q hle
      have h2 := nodeX_toffoli rest anc tgt (fun v => T (2 ^ rest.length + v)) q hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have ha : toffoliCountX m (.unitary (toLow [QOp.x x, QOp.tof c x q, QOp.x x])) = 1 := by
        rw [toffoliCountX_unitary, toffoliCount_toLow]
        rfl
      have hb : toffoliCountX m (.unitary (toLow [QOp.cnot c q])) = 0 := by
        rw [toffoliCountX_unitary, toffoliCount_toLow]
        rfl
      rw [nodeX, toffoliCountX_seq, toffoliCountX_seq, toffoliCountX_seq, toffoliCountX_seq,
        ha, hb, h1, h2, toffoliCountX_unAnd]
      simp only [List.length_cons]
      omega

/-- **Exact AND count of the measured lookup**: `2 ^ a - 2`, the ANDs the Rust prices as the
lookup's cost; the uncompute costs none. -/
theorem loadX_toffoli (addr anc tgt : List ℕ) (T : ℕ → ℕ) (h : addr.length ≤ anc.length + 1)
    (ha : addr ≠ []) : toffoliCountX m (loadXOps addr anc tgt T) = 2 ^ addr.length - 2 := by
  match addr, ha with
  | x :: rest, _ =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := nodeX_toffoli m rest anc tgt T x hle
      have h2 := nodeX_toffoli m rest anc tgt (fun v => T (2 ^ rest.length + v)) x hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have ha0 : toffoliCountX m (.unitary (toLow [QOp.x x])) = 0 := by
        rw [toffoliCountX_unitary, toffoliCount_toLow]
        rfl
      rw [loadXOps, toffoliCountX_seq, toffoliCountX_seq, toffoliCountX_seq, ha0, h1, h2]
      simp only [List.length_cons]
      omega

/-- **Exact measurement count of a measured node**: one per AND. -/
theorem nodeX_meas : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    addr.length ≤ anc.length → measCount (nodeX addr anc tgt T c) = 2 ^ addr.length - 1
  | [], _, _, _, _, _ => by simp [nodeX, measCount]
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: rest, q :: anc, tgt, T, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := nodeX_meas rest anc tgt T q hle
      have h2 := nodeX_meas rest anc tgt (fun v => T (2 ^ rest.length + v)) q hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      show measCount _ + (measCount _ + (measCount _ + (measCount _ + measCount _))) = _
      rw [h1, h2, measCount_unAnd]
      simp only [List.length_cons, measCount]
      omega

/-- **Exact measurement count of the measured lookup**: `2 ^ a - 2`. -/
theorem loadX_meas (addr anc tgt : List ℕ) (T : ℕ → ℕ) (h : addr.length ≤ anc.length + 1)
    (ha : addr ≠ []) : measCount (loadXOps addr anc tgt T) = 2 ^ addr.length - 2 := by
  match addr, ha with
  | x :: rest, _ =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := nodeX_meas rest anc tgt T x hle
      have h2 := nodeX_meas rest anc tgt (fun v => T (2 ^ rest.length + v)) x hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      show measCount _ + (measCount _ + (measCount _ + measCount _)) = _
      rw [h1, h2]
      simp only [List.length_cons, measCount]
      omega

/-- The measured form is the `condOnLast` shape of `MeasuredX.lean`, so its walks are exact. -/
theorem shapedX_nodeX : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    ShapedX (nodeX addr anc tgt T c)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _x :: rest, q :: anc, tgt, T, _c =>
      ⟨trivial, shapedX_nodeX rest anc tgt T q, trivial,
        shapedX_nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) q,
        trivial, trivial, shapedX_condOnLast _⟩

theorem shapedX_loadXOps : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ),
    ShapedX (loadXOps addr anc tgt T)
  | [], _, _, _ => trivial
  | x :: rest, anc, tgt, T =>
      ⟨trivial, shapedX_nodeX rest anc tgt T x, trivial,
        shapedX_nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) x⟩

end MeasuredCost


/-! ### The measured walks and contract -/

section MeasuredWalk

open Shor.VE2 ForShor.Lowering.Construct ForShor.Lowering.Construct.X

variable (nm : NegationMethod)

private theorem union_eq_self_singleton {L : Finset ℕ} {t : ℕ} (ht : t ∈ L) :
    L ∪ ({t} : Finset ℕ) = L := Finset.union_eq_left.mpr (by simpa using ht)

private theorem union_eq_self_pair {L : Finset ℕ} {c t : ℕ} (hc : c ∈ L) (ht : t ∈ L) :
    L ∪ ({c, t} : Finset ℕ) = L := by
  refine Finset.union_eq_left.mpr ?_
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> assumption

theorem after_czLow {c t : ℕ} {L : Finset ℕ} (hc : c ∈ L) (ht : t ∈ L) :
    QubitCount.after (czLow c t) true L = L := by
  simp [czLow, QubitCount.after, LowGate.usedQubits, union_eq_self_singleton ht,
    union_eq_self_pair hc ht]

theorem peak_czLow {c t : ℕ} {L : Finset ℕ} (hc : c ∈ L) (ht : t ∈ L) :
    LowGate.peakQubitsFor nm (czLow c t) L = L.card := by
  simp [czLow, LowGate.peakQubitsFor, QubitCount.peak, QubitCount.after, LowGate.usedQubits,
    QubitCount.scratchFor, LowGate.resources, union_eq_self_singleton ht,
    union_eq_self_pair hc ht]

theorem wf_czLow {c t : ℕ} {L : Finset ℕ} (hc : c ∈ L) (ht : t ∈ L) :
    QubitCount.WellFormed (czLow c t) true L := by
  refine ⟨?_, ?_, ?_⟩
  · show QubitCount.WellFormed (LowGate.H t) true L
    simpa [QubitCount.WellFormed, LowGate.usedQubits] using ht
  · rw [QubitCount.after]
    simp only [LowGate.usedQubits, union_eq_self_singleton ht]
    intro q hq
    simp only [LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  · rw [QubitCount.after, QubitCount.after]
    simp only [LowGate.usedQubits, union_eq_self_singleton ht, union_eq_self_pair hc ht]
    show QubitCount.WellFormed (LowGate.H t) true L
    simpa [QubitCount.WellFormed, LowGate.usedQubits] using ht

private theorem walk_unitary (ops : List QOp) (L : Finset ℕ) (h : wiresOf ops ⊆ L) :
    afterX (.unitary (toLow ops)) L = L ∧
      peakX nm (.unitary (toLow ops)) L = L.card ∧ wfX (.unitary (toLow ops)) L :=
  ⟨after_toLow_of_subset ops L h, peakQubitsFor_toLow_of_subset nm ops L h,
    wellFormed_toLow ops L h⟩

private theorem walk_unAnd {c x q : ℕ} {L : Finset ℕ} (hc : c ∈ L) (hx : x ∈ L) (hq : q ∈ L) :
    afterX (unAnd c x q) L = L ∧
      peakX nm (unAnd c x q) L = L.card ∧ wfX (unAnd c x q) L := by
  have hH : QubitCount.after (LowGate.H q) true L = L := by
    simp [QubitCount.after, LowGate.usedQubits, union_eq_self_singleton hq]
  have hins : insert q L = L := Finset.insert_eq_self.mpr hq
  refine ⟨?_, ?_, ?_⟩
  · show afterX (condOnLast (czLow c x)) (afterX (.measureReset q) (afterX (.unitary (.H q)) L))
      = L
    rw [show afterX (MLowGateX.unitary (LowGate.H q)) L = L from hH]
    rw [show afterX (MLowGateX.measureReset q) L = L from hins]
    rw [afterX_condOnLast]
    exact after_czLow hc hx
  · show max (peakX nm (.unitary (LowGate.H q)) L)
      (peakX nm (.seq (.measureReset q) (condOnLast (czLow c x)))
        (afterX (MLowGateX.unitary (LowGate.H q)) L)) = L.card
    rw [show afterX (MLowGateX.unitary (LowGate.H q)) L = L from hH]
    have h1 : peakX nm (.unitary (LowGate.H q)) L = L.card := by
      simp [peakX, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak,
        LowGate.usedQubits, QubitCount.scratchFor, LowGate.resources,
        union_eq_self_singleton hq]
    have h2 : peakX nm (.measureReset q) L = L.card := by
      simp [peakX, MLowGate.peakQubitsFor, MLowGate.peak, hins]
    have h3 : peakX nm (condOnLast (czLow c x)) L = L.card := by
      rw [peakX_condOnLast]; exact peak_czLow nm hc hx
    show max (peakX nm (.unitary (LowGate.H q)) L)
      (max (peakX nm (.measureReset q) L)
        (peakX nm (condOnLast (czLow c x)) (afterX (MLowGateX.measureReset q) L))) = L.card
    rw [show afterX (MLowGateX.measureReset q) L = L from hins, h1, h2, h3]
    simp
  · refine ⟨?_, ?_, ?_⟩
    · show QubitCount.WellFormed (LowGate.H q) true L
      simpa [QubitCount.WellFormed, LowGate.usedQubits] using hq
    · trivial
    · show wfX (condOnLast (czLow c x)) (afterX (MLowGateX.measureReset q) _)
      rw [show afterX (MLowGateX.unitary (LowGate.H q)) L = L from hH,
        show afterX (MLowGateX.measureReset q) L = L from hins]
      exact wf_czLow hc hx

/-- **The measured node's walks**: it leaves the live set it was entered with, its peak is that
live set (the AND wires are clean borrows inside it), and its forward walk is well formed. -/
theorem nodeX_walk : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ) (L : Finset ℕ),
    c ∈ L → (∀ q ∈ addr, q ∈ L) → (∀ q ∈ anc, q ∈ L) → (∀ q ∈ tgt, q ∈ L) →
    afterX (nodeX addr anc tgt T c) L = L ∧
      peakX nm (nodeX addr anc tgt T c) L = L.card ∧ wfX (nodeX addr anc tgt T c) L
  | [], _, tgt, T, c, L, hc, _, _, hT => by
      refine walk_unitary nm _ L (wiresOf_subset_of _ _ ?_)
      exact pfan_wires hc hT
  | _ :: _, [], _, _, _, L, _, _, _, _ => by
      exact ⟨rfl, rfl, trivial⟩
  | x :: rest, q :: anc, tgt, T, c, L, hc, hA, hN, hT => by
      have hxL : x ∈ L := hA x (by simp)
      have hqL : q ∈ L := hN q (by simp)
      have hrec := fun (T' : ℕ → ℕ) =>
        nodeX_walk rest anc tgt T' q L hqL (fun p hp => hA p (by simp [hp]))
          (fun p hp => hN p (by simp [hp])) hT
      have hhead := walk_unitary nm [QOp.x x, QOp.tof c x q, QOp.x x] L
        (wiresOf_subset_of _ _ (by
          intro o ho p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl <;>
            simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
            rcases hp with rfl | rfl | rfl <;> assumption))
      have hmid := walk_unitary nm [QOp.cnot c q] L
        (wiresOf_subset_of _ _ (by
          intro o ho p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          subst ho
          simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption))
      have hund := walk_unAnd nm hc hxL hqL (L := L)
      obtain ⟨ha1, ha2, ha3⟩ := hhead
      obtain ⟨hb1, hb2, hb3⟩ := hrec T
      obtain ⟨hc1, hc2, hc3⟩ := hmid
      obtain ⟨hd1, hd2, hd3⟩ := hrec (fun v => T (2 ^ rest.length + v))
      obtain ⟨he1, he2, he3⟩ := hund
      refine ⟨?_, ?_, ?_⟩
      · show afterX _ (afterX _ (afterX _ (afterX _ (afterX _ L)))) = L
        rw [ha1, hb1, hc1, hd1, he1]
      · show max (peakX nm _ L) (max (peakX nm _ (afterX _ L))
          (max (peakX nm _ (afterX _ (afterX _ L)))
            (max (peakX nm _ (afterX _ (afterX _ (afterX _ L))))
              (peakX nm _ (afterX _ (afterX _ (afterX _ (afterX _ L)))))))) = L.card
        rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2, he2]
        simp
      · refine ⟨ha3, ?_⟩
        rw [ha1]
        refine ⟨hb3, ?_⟩
        rw [hb1]
        refine ⟨hc3, ?_⟩
        rw [hc1]
        refine ⟨hd3, ?_⟩
        rw [hd1]
        exact he3

/-- **The measured lookup's walks.** -/
theorem loadXOps_walk : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ),
    (∀ q ∈ addr, q ∈ L) → (∀ q ∈ anc, q ∈ L) → (∀ q ∈ tgt, q ∈ L) →
    afterX (loadXOps addr anc tgt T) L = L ∧
      peakX nm (loadXOps addr anc tgt T) L = L.card ∧ wfX (loadXOps addr anc tgt T) L
  | [], _, tgt, T, L, _, _, hT => by
      refine walk_unitary nm _ L (wiresOf_subset_of _ _ ?_)
      exact xfan_wires hT
  | x :: rest, anc, tgt, T, L, hA, hN, hT => by
      have hxL : x ∈ L := hA x (by simp)
      have hrec := fun (T' : ℕ → ℕ) =>
        nodeX_walk nm rest anc tgt T' x L hxL (fun p hp => hA p (by simp [hp])) hN hT
      have hhead := walk_unitary nm [QOp.x x] L
        (wiresOf_subset_of _ _ (by
          intro o ho p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          subst ho
          simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          exact hxL))
      obtain ⟨ha1, ha2, ha3⟩ := hhead
      obtain ⟨hb1, hb2, hb3⟩ := hrec T
      obtain ⟨hd1, hd2, hd3⟩ := hrec (fun v => T (2 ^ rest.length + v))
      refine ⟨?_, ?_, ?_⟩
      · show afterX _ (afterX _ (afterX _ (afterX _ L))) = L
        rw [ha1, hb1, ha1, hd1]
      · show max (peakX nm _ L) (max (peakX nm _ (afterX _ L))
          (max (peakX nm _ (afterX _ (afterX _ L)))
            (peakX nm _ (afterX _ (afterX _ (afterX _ L)))))) = L.card
        rw [ha1, hb1, ha1, ha2, hb2, hd2]
        simp
      · refine ⟨ha3, ?_⟩
        rw [ha1]
        refine ⟨hb3, ?_⟩
        rw [hb1]
        refine ⟨ha3, ?_⟩
        rw [ha1]
        exact hd3

/-- The measured lookup carries no rotation: its `CZ` corrections are Clifford. -/
theorem rotationAnglesX_nodeX : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ),
    rotationAnglesX (nodeX addr anc tgt T c) = 0
  | [], _, tgt, T, c => by
      show rotationAngles (toLow (pfan c tgt (T 0))) = 0
      exact rotationAngles_toLow _
  | _ :: _, [], _, _, _ => rfl
  | x :: rest, q :: anc, tgt, T, c => by
      show rotationAnglesX _ + (rotationAnglesX _ + (rotationAnglesX _ +
        (rotationAnglesX _ + rotationAnglesX _))) = 0
      rw [rotationAnglesX_nodeX rest anc tgt T q,
        rotationAnglesX_nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) q,
        rotationAnglesX_unAnd]
      show rotationAngles (toLow [QOp.x x, QOp.tof c x q, QOp.x x]) +
        (0 + (rotationAngles (toLow [QOp.cnot c q]) + (0 + 0))) = 0
      rw [rotationAngles_toLow, rotationAngles_toLow]
      rfl

theorem rotationAnglesX_loadXOps : ∀ (addr anc tgt : List ℕ) (T : ℕ → ℕ),
    rotationAnglesX (loadXOps addr anc tgt T) = 0
  | [], _, tgt, T => by
      show rotationAngles (toLow (xfan tgt (T 0))) = 0
      exact rotationAngles_toLow _
  | x :: rest, anc, tgt, T => by
      show rotationAnglesX _ + (rotationAnglesX _ + (rotationAnglesX _ + rotationAnglesX _)) = 0
      rw [rotationAnglesX_nodeX rest anc tgt T x,
        rotationAnglesX_nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) x]
      show rotationAngles (toLow [QOp.x x]) + (0 + (rotationAngles (toLow [QOp.x x]) + 0)) = 0
      rw [rotationAngles_toLow]
      rfl

/-- The contract of the measured lookup. -/
def loadXContract (E : CostEnvX) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ) :
    CoreContractX where
  den := loadXOps addr anc tgt T
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (loadXOps addr anc tgt T) L'
  toffoli := toffoliCountX E.negation (loadXOps addr anc tgt T)
  measurements := measCount (loadXOps addr anc tgt T)
  tExact := E.tOfToffoli * (toffoliCountX E.negation (loadXOps addr anc tgt T) : ℚ)
  err := []

/-- **The validator obligation of the measured lookup**: exact ANDs, exact measurements, exact
peak, clean, well formed, and in the `condOnLast` shape. -/
theorem honoursX_loadXContract (E : CostEnvX) (addr anc tgt : List ℕ) (T : ℕ → ℕ)
    (L : Finset ℕ) (hA : ∀ q ∈ addr, q ∈ L) (hN : ∀ q ∈ anc, q ∈ L) (hT : ∀ q ∈ tgt, q ∈ L)
    (hE : E.errSoundX [] (loadXOps addr anc tgt T)) :
    HonoursX E (loadXContract E addr anc tgt T L) := by
  obtain ⟨h1, h2, h3⟩ := loadXOps_walk E.negation addr anc tgt T L hA hN hT
  exact
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := rfl
          texact_eq := by
            show E.tOfToffoli * (toffoliCountX E.negation (loadXOps addr anc tgt T) : ℚ) =
              E.tOfToffoli * (toffoliCountX E.negation (loadXOps addr anc tgt T) : ℚ) +
                ((rotationAnglesX (loadXOps addr anc tgt T)).map E.tOfAngle).sum
            rw [rotationAnglesX_loadXOps]
            simp
          err_sound := hE }
      peak_def := fun _ => rfl
      meas_eq := rfl
      live_out := h1
      coherent_spec := fun h => by simp [loadXContract] at h
      clean_spec := fun _ => rfl
      wf_den := h3
      shaped := shapedX_loadXOps addr anc tgt T }

end MeasuredWalk

end ForShor.Lowering.Construct.Lookup
