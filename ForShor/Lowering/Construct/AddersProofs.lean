import ForShor.Lowering.Construct.Adders
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Arith
import ForShor.Lowering.Construct.DirtyToffoli

/-!
# Semantics of the three `AdderSlot` adders

`DirtyToffoli` is imported only for its `wset`, measurement-leaf and `CZ` lemmas.
-/

namespace ForShor.Lowering.Construct.Adders

open Shor Shor.AF.Quotient Shor.Model ForShor.Lowering.Tree ForShor.Lowering.Construct.X

/-- The qubit layout of an adder: both registers and the carry ancillas are distinct qubits. -/
def Layout (w : ℕ) (A B C : ℕ → ℕ) : Prop :=
  (∀ i < w, ∀ j < w, A i = A j → i = j) ∧
  (∀ i < w, ∀ j < w, B i = B j → i = j) ∧
  (∀ i < w - 1, ∀ j < w - 1, C (i + 1) = C (j + 1) → i = j) ∧
  (∀ i < w, ∀ j < w, A i ≠ B j) ∧
  (∀ i < w, ∀ j < w - 1, A i ≠ C (j + 1)) ∧
  (∀ i < w, ∀ j < w - 1, B i ≠ C (j + 1))

/-- **The Cuccaro adder adds.** `b ← a + b mod 2 ^ w` for every width `w ≥ 2`, with `a` and the
clean ancilla `x` restored (`writeList` touches `b` only). -/
def cuccaroAddStmt : Prop :=
  ∀ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → (a ++ b ++ [x]).Nodup → s x = false →
    run (cuccaroAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s =
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **The reversed list subtracts**: `b ← b - a mod 2 ^ w`. -/
def cuccaroSubStmt : Prop :=
  ∀ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → (a ++ b ++ [x]).Nodup → s x = false →
    run (cuccaroSub b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s =
      writeList b ((toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) % 2 ^ b.length) s

/-- **The ancilla must be clean** (the negative control): with the ancilla in state `1` the
Cuccaro adder does not add. -/
def cuccaroDirtyAncillaStmt : Prop :=
  ∃ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length ∧ 2 ≤ b.length ∧ (a ++ b ++ [x]).Nodup ∧ s x = true ∧
    run (cuccaroAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s ≠
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **Gidney's adder adds**, coherent form: `b ← a + b mod 2 ^ w`, with `a` and all `w - 1`
carry ancillas restored to `0`. -/
def gidneyAddStmt : Prop :=
  ∀ (a b c : List ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → c.length = b.length - 1 → (a ++ b ++ c).Nodup →
    (∀ q ∈ c, s q = false) →
    run (gidneyAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
        (fun i => c.getD (i - 1) 0)) s =
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **The reversed Gidney list subtracts.** -/
def gidneySubStmt : Prop :=
  ∀ (a b c : List ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → c.length = b.length - 1 → (a ++ b ++ c).Nodup →
    (∀ q ∈ c, s q = false) →
    run (gidneySub b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
        (fun i => c.getD (i - 1) 0)) s =
      writeList b ((toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) % 2 ^ b.length) s

/-- **The measured form is the coherent form, branch by branch.** The `w - 1` AND uncomputes
make `2 ^ (w - 1)` equally weighted records, and on every one of them the state is the basis
state the coherent list computes, with every carry ancilla returned to `|0⟩`: the `condOnLast`
`CZ` fixups remove the whole outcome dependence. -/
def gidneyMeasuredStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (w : ℕ) (A B C : ℕ → ℕ) (b : qs.Basis),
    2 ≤ w → Layout w A B C → (∀ i < w - 1, RegEncoding.bit (C (i + 1)) b = false) →
      (evalChX (gidneyAddX w A B C) [⟨1, [], qs.ket b⟩]).length = 2 ^ (w - 1) ∧
      ∀ l ∈ evalChX (gidneyAddX w A B C) [⟨1, [], qs.ket b⟩],
        l.st = (((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (w - 1)) •
          qs.ket (runQ (gidneyAdd w A B C) b)

/-- **The `CZ` fixup is necessary** (the negative control): the same circuit with the
`condOnLast` corrections deleted does not agree with the coherent form on every branch. -/
def gidneyMeasuredNeedsCorrectionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs],
    ∃ (A B C : ℕ → ℕ) (b : qs.Basis),
      Layout 2 A B C ∧ RegEncoding.bit (C 1) b = false ∧
      ∃ l ∈ evalChX
          (.seq (.unitary (toLow (gidHead 0 A B C)))
            (.seq (.unitary (.H (C 1))) (.seq (.measureReset (C 1))
              (.unitary (toLow [QOp.cnot (A 0) (B 0)]))))) [⟨1, [], qs.ket b⟩],
        l.st ≠ ((1 : ℂ) / Real.sqrt (2 : ℝ)) • qs.ket (runQ (gidneyAdd 2 A B C) b)

/-- **The sliced adder is the shifted add.** At the surviving width `w - shift ≥ 2` the
construction performs `dst := dst + 2 ^ shift * src mod 2 ^ w`, the semantics of
`LowGate.AddScaled dst src false shift`: only the surviving bits of `src` are added, and the
bits shifted out of the register do not change the result. -/
def slicedAddStmt : Prop :=
  ∀ (src dst : List ℕ) (x shift : ℕ) (s : ModelBasis),
    src.length = dst.length → 2 ≤ dst.length - shift → (src ++ dst ++ [x]).Nodup →
    s x = false →
    run (slicedAdd dst.length shift false (fun i => src.getD i 0)
        (fun i => dst.getD i 0) x) s =
      writeList dst ((toNatList dst s + 2 ^ shift * toNatList src s) % 2 ^ dst.length) s

/-- The negated source: `dst := dst - 2 ^ shift * src mod 2 ^ w`. -/
def slicedSubStmt : Prop :=
  ∀ (src dst : List ℕ) (x shift : ℕ) (s : ModelBasis),
    src.length = dst.length → 2 ≤ dst.length - shift → (src ++ dst ++ [x]).Nodup →
    s x = false →
    run (slicedAdd dst.length shift true (fun i => src.getD i 0)
        (fun i => dst.getD i 0) x) s =
      writeList dst ((toNatList dst s +
        (2 ^ dst.length - (2 ^ shift * toNatList src s) % 2 ^ dst.length)) % 2 ^ dst.length) s

/-! ## End of the verbatim statement layer -/

open Shor.AF.Quotient.PQ1a

/-! ## N1  Three-family stream invariant -/

/-- A basis state `s` carries the stream `fs` on the tagged wires `p ∈ dom` (wire map `wr`) and
agrees with `b` off the image of `dom`. Tags: `0 ↦ A`, `1 ↦ B`, `2 ↦ ancilla`. -/
def sf_Inv3 (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs : Fin 3 × ℕ → Bool) : Prop :=
  (∀ p, dom p → s (wr p) = fs p) ∧ ∀ q, (∀ p, dom p → q ≠ wr p) → s q = b q

/-- The wire map: `A`, `B` and an ancilla family `D`. -/
def sf_wr (A B D : ℕ → ℕ) : Fin 3 × ℕ → ℕ
  | (0, i) => A i
  | (1, i) => B i
  | (2, i) => D i

/-- The validity domain: `A i`, `B i` for `i < n`, `D i` for `i < nd`. -/
def sf_dom (n nd : ℕ) : Fin 3 × ℕ → Prop
  | (0, i) => i < n
  | (1, i) => i < n
  | (2, i) => i < nd

/-- The initial stream: every wire holds its `b` value. -/
def sf_fs0 (wr : Fin 3 × ℕ → ℕ) (b : ModelBasis) : Fin 3 × ℕ → Bool := fun p => b (wr p)

-- BEGIN sf_Inv3_init
theorem sf_Inv3_init (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b : ModelBasis) :
    sf_Inv3 wr dom b b (sf_fs0 wr b) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
-- END sf_Inv3_init

-- BEGIN sf_Inv3_congr
theorem sf_Inv3_congr (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs fs' : Fin 3 × ℕ → Bool) (h : ∀ p, dom p → fs p = fs' p) (hI : sf_Inv3 wr dom b s fs) :
    sf_Inv3 wr dom b s fs' := by
  exact ⟨fun p hp => (hI.1 p hp).trans (h p hp), hI.2⟩
-- END sf_Inv3_congr

-- BEGIN sf_Inv3_x
theorem sf_Inv3_upd (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs : Fin 3 × ℕ → Bool) (q : Fin 3 × ℕ) (hq : dom q) (v : Bool)
    (hinj : ∀ p q, dom p → dom q → wr p = wr q → p = q) (hI : sf_Inv3 wr dom b s fs) :
    sf_Inv3 wr dom b (Function.update s (wr q) v) (Function.update fs q v) := by
  refine ⟨fun p hp => ?_, fun q' hq' => ?_⟩
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : wr p ≠ wr q := fun e => hpq (hinj p q hp hq e)
      rw [Function.update_of_ne hne, Function.update_of_ne hpq]; exact hI.1 p hp
  · have : q' ≠ wr q := hq' q hq
    rw [Function.update_of_ne this]; exact hI.2 q' hq'

theorem sf_Inv3_x (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs : Fin 3 × ℕ → Bool) (p : Fin 3 × ℕ) (hp : dom p)
    (hinj : ∀ p q, dom p → dom q → wr p = wr q → p = q) (hI : sf_Inv3 wr dom b s fs) :
    sf_Inv3 wr dom b (QOp.apply (QOp.x (wr p)) s) (Function.update fs p (!fs p)) := by
  have := sf_Inv3_upd wr dom b s fs p hp (!fs p) hinj hI
  rw [sf_apply_x, hI.1 p hp]; exact this
-- END sf_Inv3_x

-- BEGIN sf_Inv3_cnot
theorem sf_Inv3_cnot (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs : Fin 3 × ℕ → Bool) (p q : Fin 3 × ℕ) (hp : dom p) (hq : dom q) (hpq : p ≠ q)
    (hinj : ∀ p q, dom p → dom q → wr p = wr q → p = q) (hI : sf_Inv3 wr dom b s fs) :
    sf_Inv3 wr dom b (QOp.apply (QOp.cnot (wr p) (wr q)) s)
      (Function.update fs q (xor (fs q) (fs p))) := by
  have hne : wr p ≠ wr q := fun e => hpq (hinj p q hp hq e)
  rw [sf_apply_cnot_of_ne _ _ hne, hI.1 p hp, hI.1 q hq]
  exact sf_Inv3_upd wr dom b s fs q hq _ hinj hI
-- END sf_Inv3_cnot

-- BEGIN sf_Inv3_tof
theorem sf_Inv3_tof (wr : Fin 3 × ℕ → ℕ) (dom : Fin 3 × ℕ → Prop) (b s : ModelBasis)
    (fs : Fin 3 × ℕ → Bool) (p q r : Fin 3 × ℕ) (hp : dom p) (hq : dom q) (hr : dom r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hinj : ∀ p q, dom p → dom q → wr p = wr q → p = q) (hI : sf_Inv3 wr dom b s fs) :
    sf_Inv3 wr dom b (QOp.apply (QOp.tof (wr p) (wr q) (wr r)) s)
      (Function.update fs r (xor (fs r) (fs p && fs q))) := by
  have h1 : wr p ≠ wr q := fun e => hpq (hinj p q hp hq e)
  have h2 : wr p ≠ wr r := fun e => hpr (hinj p r hp hr e)
  have h3 : wr q ≠ wr r := fun e => hqr (hinj q r hq hr e)
  rw [sf_apply_tof_of_ne _ _ _ h1 h2 h3, hI.1 p hp, hI.1 q hq, hI.1 r hr]
  exact sf_Inv3_upd wr dom b s fs r hr _ hinj hI
-- END sf_Inv3_tof

/-- The tagged wire map is injective on the domain once `A`, `B` are distinct (`sf_Dist`) and
the ancilla family is distinct from both and injective. -/
-- BEGIN sf_wr_inj
theorem sf_wr_inj (A B D : ℕ → ℕ) (n nd : ℕ) (hD : sf_Dist A B n)
    (hDi : ∀ i < nd, ∀ j < nd, D i = D j → i = j)
    (hDA : ∀ i < nd, ∀ j < n, D i ≠ A j) (hDB : ∀ i < nd, ∀ j < n, D i ≠ B j) :
    ∀ p q, sf_dom n nd p → sf_dom n nd q → sf_wr A B D p = sf_wr A B D q → p = q := by
  obtain ⟨hA, hB, hAB⟩ := hD
  rintro ⟨t, i⟩ ⟨t', j⟩ hp hq he
  fin_cases t <;> fin_cases t' <;> simp only [sf_dom, sf_wr] at hp hq he
  · simp [hA i hp j hq he]
  · exact absurd he (hAB i hp j hq)
  · exact absurd he.symm (hDA j hq i hp)
  · exact absurd he.symm (hAB j hq i hp)
  · simp [hB i hp j hq he]
  · exact absurd he.symm (hDB j hq i hp)
  · exact absurd he (hDA i hp j hq)
  · exact absurd he (hDB i hp j hq)
  · simp [hDi i hp j hq he]
-- END sf_wr_inj

/-! ## N2  Boolean identities -/

/-- The unwind identity: `(a ⊕ c) ∧ ¬(b ⊕ c) = a ⊕ maj a b c`. -/
-- BEGIN sf_bid_unwind
theorem sf_bid_unwind (a b c : Bool) :
    ((xor a c) && !(xor b c)) = xor a (sf_maj a b c) := by
  cases a <;> cases b <;> cases c <;> decide
-- END sf_bid_unwind

/-- Gidney's carry in the `(a ⊕ c, b ⊕ c)` frame: `(a ⊕ c) ∧ (b ⊕ c) ⊕ c = maj a b c`. -/
-- BEGIN sf_bid_gid
theorem sf_bid_gid (a b c : Bool) :
    xor ((xor a c) && (xor b c)) c = sf_maj a b c := by
  cases a <;> cases b <;> cases c <;> decide
-- END sf_bid_gid

/-- The carry recursion. -/
-- BEGIN sf_cy_succ
theorem sf_cy_succ (α β : ℕ → Bool) (j : ℕ) :
    sf_cy α β (j + 1) = sf_maj (α j) (β j) (sf_cy α β j) := by
  rfl
-- END sf_cy_succ

/-! ## N3  Readout and layout adapters -/

/-- A state that holds `sbit` on the target register and is unchanged elsewhere is
`writeList b ((a + b) mod 2^w)`. -/
-- BEGIN sf_stream_readout
theorem sf_stream_readout (a b : List ℕ) (s s' : ModelBasis)
    (hl : a.length = b.length) (hb : b.Nodup)
    (h1 : ∀ i < b.length, s' (sf_at b i) =
      sf_sbit (fun i => s (sf_at a i)) (fun i => s (sf_at b i)) i)
    (h2 : ∀ q, q ∉ b → s' q = s q) :
    s' = writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s := by
  refine sf_writeList_unique b hb _ s s' h2 ?_
  have hX : toNatList a s = sf_val (fun i => s (sf_at a i)) b.length := by
    rw [sf_toNatList_val a s, hl]
  rw [sf_toNatList_val b s', Nat.mod_mod, hX, sf_toNatList_val b s, sf_sum_mod]
  exact sf_K_val_congr _ _ _ (fun i hi => h1 i hi)
-- END sf_stream_readout

/-- Nodup of the concatenation gives the Cuccaro layout (`sf_Dist` plus the ancilla). -/
-- BEGIN sf_cuc_layout
theorem sf_cuc_layout (a b : List ℕ) (x : ℕ) (hl : a.length = b.length)
    (hn : (a ++ b ++ [x]).Nodup) :
    sf_Dist (sf_at a) (sf_at b) b.length ∧ (∀ i < b.length, x ≠ sf_at a i) ∧
      (∀ i < b.length, x ≠ sf_at b i) ∧ b.Nodup := by
  have h := List.nodup_append.1 hn
  have hab := sf_Dist_of_nodup a b h.1 hl
  rw [hl] at hab
  have hbn : b.Nodup := (List.nodup_append.1 h.1).2.1
  refine ⟨hab, fun i hi e => ?_, fun i hi e => ?_, hbn⟩
  · exact h.2.2 _ (List.mem_append_left _ (sf_at_mem a i (hl ▸ hi))) x
      (List.mem_singleton_self x) e.symm
  · exact h.2.2 _ (List.mem_append_right _ (sf_at_mem b i hi)) x
      (List.mem_singleton_self x) e.symm
-- END sf_cuc_layout

/-- Nodup of the concatenation gives the Gidney `Layout`. -/
-- BEGIN sf_layout_of_nodup
theorem sf_layout_of_nodup (a b c : List ℕ) (hl : a.length = b.length)
    (hc : c.length = b.length - 1) (hn : (a ++ b ++ c).Nodup) :
    Layout b.length (sf_at a) (sf_at b) (fun i => c.getD (i - 1) 0) ∧ b.Nodup := by
  have h := List.nodup_append.1 hn
  have h1 := List.nodup_append.1 h.1
  have hab := sf_Dist_of_nodup a b h.1 hl
  rw [hl] at hab
  have hcl : ∀ j (hj : j < b.length - 1), c.getD j 0 = c[j]'(by omega) := fun j hj => by
    simp [List.getElem?_eq_getElem (show j < c.length by omega)]
  have hcm : ∀ j < b.length - 1, c.getD j 0 ∈ c := fun j hj => by
    rw [hcl j hj]; exact List.getElem_mem _
  refine ⟨⟨hab.1, hab.2.1, ?_, hab.2.2, ?_, ?_⟩, h1.2.1⟩
  · intro i hi j hj e
    simp only [Nat.add_sub_cancel] at e
    rw [hcl i hi, hcl j hj] at e
    exact (List.Nodup.getElem_inj_iff h.2.1).1 e
  · intro i hi j hj e
    simp only [Nat.add_sub_cancel] at e
    exact h.2.2 _ (List.mem_append_left _ (sf_at_mem a i (hl ▸ hi))) _ (hcm j hj) e
  · intro i hi j hj e
    simp only [Nat.add_sub_cancel] at e
    exact h.2.2 _ (List.mem_append_right _ (sf_at_mem b i hi)) _ (hcm j hj) e
-- END sf_layout_of_nodup

/-! ## N4  Cuccaro stream theorem -/

-- BEGIN sf_BL_cuc2
def sf_S3 (fa fb fx : ℕ → Bool) : Fin 3 × ℕ → Bool
  | (0, j) => fa j
  | (1, j) => fb j
  | (2, j) => fx j

abbrev sf_CI (N : ℕ) (A B : ℕ → ℕ) (x : ℕ) (b : ModelBasis) (fa fb fx : ℕ → Bool)
    (s : ModelBasis) : Prop :=
  sf_Inv3 (sf_wr A B (fun _ => x)) (sf_dom N 1) b s (sf_S3 fa fb fx)

def sf_CHyp (N : ℕ) (A B : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ p q, sf_dom N 1 p → sf_dom N 1 q →
    sf_wr A B (fun _ => x) p = sf_wr A B (fun _ => x) q → p = q

theorem sf_CHyp_of (N : ℕ) (A B : ℕ → ℕ) (x : ℕ) (hD : sf_Dist A B N)
    (hxA : ∀ i < N, x ≠ A i) (hxB : ∀ i < N, x ≠ B i) : sf_CHyp N A B x :=
  sf_wr_inj A B (fun _ => x) N 1 hD (fun i hi j hj _ => by omega)
    (fun i _ j hj => hxA j hj) (fun i _ j hj => hxB j hj)

theorem sf_S3_updA (fa fb fx : ℕ → Bool) (j : ℕ) (v : Bool) :
    Function.update (sf_S3 fa fb fx) (0, j) v = sf_S3 (Function.update fa j v) fb fx := by
  funext ⟨t, j'⟩; fin_cases t <;> simp [sf_S3, Function.update_apply]

theorem sf_S3_updB (fa fb fx : ℕ → Bool) (j : ℕ) (v : Bool) :
    Function.update (sf_S3 fa fb fx) (1, j) v = sf_S3 fa (Function.update fb j v) fx := by
  funext ⟨t, j'⟩; fin_cases t <;> simp [sf_S3, Function.update_apply]

theorem sf_S3_updX (fa fb fx : ℕ → Bool) (j : ℕ) (v : Bool) :
    Function.update (sf_S3 fa fb fx) (2, j) v = sf_S3 fa fb (Function.update fx j v) := by
  funext ⟨t, j'⟩; fin_cases t <;> simp [sf_S3, Function.update_apply]

theorem sf_ci_congr {N A B x b fa fb fx fa' fb' fx' s}
    (ha : ∀ j < N, fa j = fa' j) (hb : ∀ j < N, fb j = fb' j) (hx : fx 0 = fx' 0)
    (h : sf_CI N A B x b fa fb fx s) : sf_CI N A B x b fa' fb' fx' s := by
  refine sf_Inv3_congr _ _ _ _ _ _ ?_ h
  rintro ⟨t, j⟩ hj
  fin_cases t
  · exact ha j hj
  · exact hb j hj
  · have : j = 0 := by simpa [sf_dom] using hj
    subst this; exact hx

theorem sf_ci_init {N A B x b} (fa fb fx : ℕ → Bool) (hfx : fx 0 = b x)
    (hfa : ∀ j < N, fa j = b (A j)) (hfb : ∀ j < N, fb j = b (B j)) :
    sf_CI N A B x b fa fb fx b := by
  refine sf_Inv3_congr _ _ _ _ _ _ ?_ (sf_Inv3_init (sf_wr A B (fun _ => x)) (sf_dom N 1) b)
  rintro ⟨t, j⟩ hj
  fin_cases t
  · exact (hfa j hj).symm
  · exact (hfb j hj).symm
  · have : j = 0 := by simpa [sf_dom] using hj
    subst this; simp [sf_fs0, sf_wr, sf_S3, hfx]

theorem sf_ci_BL {N A B x b fa fb fx s'} (h : sf_CI N A B x b fa fb fx s')
    (hfa : ∀ i < N, fa i = b (A i)) (hfx : fx 0 = b x) :
    (∀ i < N, s' (B i) = fb i) ∧ ∀ q, (∀ i < N, q ≠ B i) → s' q = b q := by
  refine ⟨fun i hi => h.1 (1, i) hi, fun q hq => ?_⟩
  by_cases hA : ∃ i < N, q = A i
  · obtain ⟨i, hi, rfl⟩ := hA
    exact (h.1 (0, i) hi).trans (hfa i hi)
  by_cases hX : q = x
  · subst hX; exact (h.1 (2, 0) (by simp [sf_dom])).trans hfx
  refine h.2 q ?_
  rintro ⟨t, i⟩ hp
  fin_cases t
  · exact fun e => hA ⟨i, hp, e⟩
  · exact hq i hp
  · exact hX

theorem sf_ci_cnotAB {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i j : ℕ) (hi' : i < N)
    (hj : j < N) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa (Function.update fb j (xor (fb j) (fa i))) fx
      ((QOp.cnot (A i) (B j)).apply s) := by
  have := sf_Inv3_cnot _ _ b s _ (0, i) (1, j) hi' hj (by simp) hi h
  rw [sf_S3_updB] at this; exact this

theorem sf_ci_cnotAX {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i : ℕ) (hi' : i < N)
    (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa fb (Function.update fx 0 (xor (fx 0) (fa i)))
      ((QOp.cnot (A i) x).apply s) := by
  have := sf_Inv3_cnot _ _ b s _ (0, i) (2, 0) hi' (by simp [sf_dom]) (by simp) hi h
  rw [sf_S3_updX] at this; exact this

theorem sf_ci_cnotAA {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i j : ℕ) (hi' : i < N)
    (hj : j < N) (hij : i ≠ j) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b (Function.update fa j (xor (fa j) (fa i))) fb fx
      ((QOp.cnot (A i) (A j)).apply s) := by
  have := sf_Inv3_cnot _ _ b s _ (0, i) (0, j) hi' hj (by simpa using hij) hi h
  rw [sf_S3_updA] at this; exact this

theorem sf_ci_cnotXB {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (j : ℕ) (hj : j < N)
    (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa (Function.update fb j (xor (fb j) (fx 0))) fx
      ((QOp.cnot x (B j)).apply s) := by
  have := sf_Inv3_cnot _ _ b s _ (2, 0) (1, j) (by simp [sf_dom]) hj (by simp) hi h
  rw [sf_S3_updB] at this; exact this

theorem sf_ci_xB {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (j : ℕ) (hj : j < N)
    (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa (Function.update fb j (!fb j)) fx ((QOp.x (B j)).apply s) := by
  have := sf_Inv3_x _ _ b s _ (1, j) hj hi h
  rw [sf_S3_updB] at this; exact this

theorem sf_ci_tofABX {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i j : ℕ) (hi' : i < N)
    (hj : j < N) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa fb (Function.update fx 0 (xor (fx 0) (fa i && fb j)))
      ((QOp.tof (A i) (B j) x).apply s) := by
  have := sf_Inv3_tof _ _ b s _ (0, i) (1, j) (2, 0) hi' hj (by simp [sf_dom]) (by simp)
    (by simp) (by simp) hi h
  rw [sf_S3_updX] at this; exact this

theorem sf_ci_tofXBA {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (j i : ℕ) (hj : j < N)
    (hi' : i < N) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b (Function.update fa i (xor (fa i) (fx 0 && fb j))) fb fx
      ((QOp.tof x (B j) (A i)).apply s) := by
  have := sf_Inv3_tof _ _ b s _ (2, 0) (1, j) (0, i) (by simp [sf_dom]) hj hi' (by simp)
    (by simp) (by simp) hi h
  rw [sf_S3_updA] at this; exact this

theorem sf_ci_tofABA {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i j l : ℕ) (hi' : i < N)
    (hj : j < N) (hl : l < N) (hil : i ≠ l) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b (Function.update fa l (xor (fa l) (fa i && fb j))) fb fx
      ((QOp.tof (A i) (B j) (A l)).apply s) := by
  have := sf_Inv3_tof _ _ b s _ (0, i) (1, j) (0, l) hi' hj hl (by simp) (by simpa using hil)
    (by simp) hi h
  rw [sf_S3_updA] at this; exact this

theorem sf_ci_tofABB {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (i j l : ℕ) (hi' : i < N)
    (hj : j < N) (hl : l < N) (hjl : j ≠ l) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa (Function.update fb l (xor (fb l) (fa i && fb j))) fx
      ((QOp.tof (A i) (B j) (B l)).apply s) := by
  have := sf_Inv3_tof _ _ b s _ (0, i) (1, j) (1, l) hi' hj hl (by simp) (by simp)
    (by simpa using hjl) hi h
  rw [sf_S3_updB] at this; exact this

theorem sf_ci_tofXBB {N A B x b fa fb fx s} (hi : sf_CHyp N A B x) (j l : ℕ) (hj : j < N)
    (hl : l < N) (hjl : j ≠ l) (h : sf_CI N A B x b fa fb fx s) :
    sf_CI N A B x b fa (Function.update fb l (xor (fb l) (fx 0 && fb j))) fx
      ((QOp.tof x (B j) (B l)).apply s) := by
  have := sf_Inv3_tof _ _ b s _ (2, 0) (1, j) (1, l) (by simp [sf_dom]) hj hl (by simp)
    (by simp) (by simpa using hjl) hi h
  rw [sf_S3_updB] at this; exact this

theorem sf_BL_cuc2 (A B : ℕ → ℕ) (s : ModelBasis) (hD : sf_Dist A B 2) :
    (∀ i < 2, run (cuc2 A B) s (B i) =
      sf_sbit (fun i => s (A i)) (fun i => s (B i)) i) ∧
    (∀ q, (∀ i < 2, q ≠ B i) → run (cuc2 A B) s q = s q) := by
  obtain ⟨hA, hB, hAB⟩ := hD
  have hAB' : ∀ i < 2, ∀ j < 2, A i ≠ B j := hAB
  set x := A 0 + A 1 + B 0 + B 1 + 1 with hxdef
  have hxA : ∀ i < 2, x ≠ A i := by
    intro i hi; interval_cases i <;> omega
  have hxB : ∀ i < 2, x ≠ B i := by
    intro i hi; interval_cases i <;> omega
  have hi := sf_CHyp_of 2 A B x ⟨hA, hB, hAB⟩ hxA hxB
  have h0 := sf_ci_init (N := 2) (A := A) (B := B) (x := x) (b := s) (fun i => s (A i))
    (fun i => s (B i)) (fun _ => s x) rfl (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 := sf_ci_tofABB hi 0 0 1 (by omega) (by omega) (by omega) (by omega) h0
  have h2 := sf_ci_cnotAB hi 0 0 (by omega) (by omega) h1
  have h3 := sf_ci_cnotAB hi 1 1 (by omega) (by omega) h2
  have hr : run (cuc2 A B) s = (QOp.cnot (A 1) (B 1)).apply ((QOp.cnot (A 0) (B 0)).apply
      ((QOp.tof (A 0) (B 0) (B 1)).apply s)) := rfl
  rw [hr]
  obtain ⟨hb1, hb2⟩ := sf_ci_BL h3 (fun _ _ => rfl) rfl
  refine ⟨fun i hi => ?_, hb2⟩
  rw [hb1 i hi]
  interval_cases i <;>
  · cases e1 : s (A 0) <;> cases e2 : s (B 0) <;> cases e3 : s (B 1) <;> cases e4 : s (A 1) <;>
      simp [sf_sbit, sf_cy, sf_maj, Function.update_apply, e1, e2, e3, e4]
-- END sf_BL_cuc2

-- BEGIN sf_BL_cuc3
theorem sf_BL_cuc3 (A B : ℕ → ℕ) (x : ℕ) (s : ModelBasis) (hD : sf_Dist A B 3)
    (hxA : ∀ i < 3, x ≠ A i) (hxB : ∀ i < 3, x ≠ B i) (hx : s x = false) :
    (∀ i < 3, run (cuc3 A B x) s (B i) =
      sf_sbit (fun i => s (A i)) (fun i => s (B i)) i) ∧
    (∀ q, (∀ i < 3, q ≠ B i) → run (cuc3 A B x) s q = s q) := by
  have hi := sf_CHyp_of 3 A B x hD hxA hxB
  have h0 := sf_ci_init (N := 3) (A := A) (B := B) (x := x) (b := s) (fun i => s (A i))
    (fun i => s (B i)) (fun _ => false) hx.symm (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 := sf_ci_cnotAB hi 1 1 (by omega) (by omega) h0
  have h2 := sf_ci_cnotAX hi 1 (by omega) h1
  have h3 := sf_ci_tofABX hi 0 0 (by omega) (by omega) h2
  have h4 := sf_ci_cnotAB hi 1 2 (by omega) (by omega) h3
  have h5 := sf_ci_tofXBB hi 1 2 (by omega) (by omega) (by omega) h4
  have h6 := sf_ci_cnotXB hi 1 (by omega) h5
  have h7 := sf_ci_tofABX hi 0 0 (by omega) (by omega) h6
  have h8 := sf_ci_cnotAX hi 1 (by omega) h7
  have h9 := sf_ci_cnotAB hi 0 0 (by omega) (by omega) h8
  have h10 := sf_ci_cnotAB hi 1 1 (by omega) (by omega) h9
  have h11 := sf_ci_cnotAB hi 2 2 (by omega) (by omega) h10
  have hr : run (cuc3 A B x) s = (QOp.cnot (A 2) (B 2)).apply ((QOp.cnot (A 1) (B 1)).apply
      ((QOp.cnot (A 0) (B 0)).apply ((QOp.cnot (A 1) x).apply ((QOp.tof (A 0) (B 0) x).apply
      ((QOp.cnot x (B 1)).apply ((QOp.tof x (B 1) (B 2)).apply ((QOp.cnot (A 1) (B 2)).apply
      ((QOp.tof (A 0) (B 0) x).apply ((QOp.cnot (A 1) x).apply
      ((QOp.cnot (A 1) (B 1)).apply s)))))))))) := rfl
  rw [hr]
  obtain ⟨hb1, hb2⟩ := sf_ci_BL h11 (fun _ _ => rfl) (by
    simp only [Function.update_self, hx]
    cases e1 : s (A 0) <;> cases e2 : s (B 0) <;> cases e4 : s (A 1) <;>
      simp [Function.update_apply, e1, e2, e4])
  refine ⟨fun i hi => ?_, hb2⟩
  rw [hb1 i hi]
  interval_cases i <;>
  · cases e1 : s (A 0) <;> cases e2 : s (B 0) <;> cases e3 : s (B 1) <;> cases e4 : s (A 1) <;>
      cases e5 : s (A 2) <;> cases e6 : s (B 2) <;>
      simp [sf_sbit, sf_cy, sf_maj, Function.update_apply, e1, e2, e3, e4, e5, e6]
-- END sf_BL_cuc3

/-- General width `k + 4`. Proof by the phases P-a..P-g of the sketch. -/
-- BEGIN sf_BL_cucBig
theorem sf_run_range_succ (f : ℕ → QOp) (r : ℕ) (s : ModelBasis) :
    run ((List.range (r + 1)).map f) s = (f r).apply (run ((List.range r).map f) s) := by
  simp [List.range_succ, sf_run_append, sf_K_run_one]

theorem sf_blk_asc {N A B x b} {s : ModelBasis} (f : ℕ → QOp) (Fa Fb Fx : ℕ → ℕ → Bool) (m : ℕ)
    (h0 : sf_CI N A B x b (Fa 0) (Fb 0) (Fx 0) s)
    (step : ∀ r < m, ∀ s', sf_CI N A B x b (Fa r) (Fb r) (Fx r) s' →
      sf_CI N A B x b (Fa (r + 1)) (Fb (r + 1)) (Fx (r + 1)) ((f r).apply s')) :
    sf_CI N A B x b (Fa m) (Fb m) (Fx m) (run ((List.range m).map f) s) := by
  induction m with
  | zero => simpa [sf_run_nil] using h0
  | succ m ih =>
    rw [sf_run_range_succ]
    exact step m (by omega) _ (ih (fun r hr => step r (by omega)))

theorem sf_blk_desc (f : ℕ → QOp) (P : ℕ → ModelBasis → Prop) (m : ℕ)
    (step : ∀ r < m, ∀ s', P (r + 1) s' → P r ((f r).apply s')) :
    ∀ s, P m s → P 0 (run ((List.range m).map f).reverse s) := by
  induction m with
  | zero => intro s h; simpa [sf_run_nil] using h
  | succ m ih =>
    intro s h
    have : run ((List.range (m + 1)).map f).reverse s =
        run ((List.range m).map f).reverse ((f m).apply s) := by
      simp [List.range_succ, sf_run_cons]
    rw [this]
    exact ih (fun r hr => step r (by omega)) _ (step m (by omega) _ h)

theorem sf_bool_chain (a a' b c : Bool) :
    xor (xor a a') ((xor a c) && (xor b a)) = xor a' (sf_maj a b c) := by
  cases a <;> cases a' <;> cases b <;> cases c <;> decide

theorem sf_bool_unwind (a a' b c : Bool) :
    xor (xor a' (sf_maj a b c)) ((xor a c) && !(xor b c)) = xor a a' := by
  cases a <;> cases a' <;> cases b <;> cases c <;> decide

theorem sf_bool_top (t a b c : Bool) :
    xor (xor t a) ((xor a c) && (xor b a)) = xor t (sf_maj a b c) := by
  cases a <;> cases t <;> cases b <;> cases c <;> decide

theorem sf_bool_negc (a b c : Bool) : xor (!(xor b a)) (xor a c) = !(xor b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem sf_bool_pos (a b c : Bool) : xor (xor b a) (xor a c) = xor b c := by
  cases a <;> cases b <;> cases c <;> decide

def sf_FA3 (k : ℕ) (α : ℕ → Bool) (j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ k + 1 then xor (α j) (α (j + 1)) else α j
def sf_FB3 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ k + 2 then xor (β j) (α j) else β j
def sf_FA4 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if j = 1 then xor (α 2) (sf_cy α β 2) else sf_FA3 k α j
def sf_FA5 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ k + 1 then xor (α (j + 1)) (sf_cy α β (j + 1)) else α j
def sf_FB6 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if j = k + 3 then xor (β j) (sf_cy α β j) else sf_FB3 k α β j
def sf_FB7 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ k + 1 then !(sf_FB6 k α β j) else sf_FB6 k α β j
def sf_FB8 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if j = 1 then xor (sf_FB7 k α β 1) (xor (α 1) (sf_cy α β 1)) else sf_FB7 k α β j
def sf_FB9 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ k + 1 then !(xor (β j) (sf_cy α β j)) else xor (β j) (sf_cy α β j)
def sf_FA10 (k : ℕ) (α β : ℕ → Bool) (j : ℕ) : Bool :=
  if 2 ≤ j ∧ j ≤ k + 1 then xor (α j) (α (j + 1)) else sf_FA5 k α β j
def sf_FB13 (α β : ℕ → Bool) (j : ℕ) : Bool := xor (β j) (sf_cy α β j)

theorem sf_cy0 (α β : ℕ → Bool) : sf_cy α β 0 = false := rfl
theorem sf_cy1 (α β : ℕ → Bool) : sf_cy α β 1 = (α 0 && β 0) := by
  rw [sf_prod_id_bot]; rfl

-- segment 1
theorem sf_cs1 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b α β fx s) :
    sf_CI N A B x b α (sf_FB3 k α β) fx
      (run ((List.range (k + 2)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 1)))) s) := by
  subst hN
  refine sf_blk_asc (fun i => QOp.cnot (A (i + 1)) (B (i + 1))) (fun _ => α)
    (fun r j => if 1 ≤ j ∧ j ≤ r then xor (β j) (α j) else β j) (fun _ => fx) (k + 2)
    (sf_ci_congr (fun _ _ => rfl) (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega)) rfl h) ?_
  intro r hr s' h'
  have := sf_ci_cnotAB hi (r + 1) (r + 1) (by omega) (by omega) h'
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 2
theorem sf_cs2 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool)
    (h : sf_CI N A B x b α (sf_FB3 k α β) (fun _ => false) s) :
    sf_CI N A B x b α (sf_FB3 k α β) (fun _ => α 1) (run [QOp.cnot (A 1) x] s) := by
  subst hN
  have := sf_ci_cnotAX hi 1 (by omega) h
  exact sf_ci_congr (fun _ _ => rfl) (fun _ _ => rfl) (by simp) this

-- segment 3
theorem sf_cs3 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b α (sf_FB3 k α β) fx s) :
    sf_CI N A B x b (sf_FA3 k α) (sf_FB3 k α β) fx
      (run ((List.range (k + 1)).map (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))) s) := by
  subst hN
  refine sf_blk_asc (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))
    (fun r j => if 1 ≤ j ∧ j ≤ r then xor (α j) (α (j + 1)) else α j) (fun _ => sf_FB3 k α β)
    (fun _ => fx) (k + 1)
    (sf_ci_congr (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega)) (fun _ _ => rfl)
      rfl h) ?_
  intro r hr s' h'
  have := sf_ci_cnotAA hi (r + 2) (r + 1) (by omega) (by omega) (by omega) h'
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 4
theorem sf_cs4 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA3 k α) (sf_FB3 k α β) (fun _ => α 1) s) :
    sf_CI N A B x b (sf_FA4 k α β) (sf_FB3 k α β) (fun _ => xor (α 1) (sf_cy α β 1))
      (run [QOp.tof (A 0) (B 0) x, QOp.tof x (B 1) (A 1)] s) := by
  subst hN
  have h1 := sf_ci_tofABX hi 0 0 (by omega) (by omega) h
  have h2 := sf_ci_tofXBA hi 1 1 (by omega) (by omega) h1
  have key := sf_bool_chain (α 1) (α 2) (β 1) (sf_cy α β 1)
  have e0 : sf_FA3 k α 0 = α 0 := by simp [sf_FA3]
  have e1 : sf_FA3 k α 1 = xor (α 1) (α 2) := by simp [sf_FA3]
  have f0 : sf_FB3 k α β 0 = β 0 := by simp [sf_FB3]
  have f1 : sf_FB3 k α β 1 = xor (β 1) (α 1) := by simp [sf_FB3]
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) (by simp [e0, f0, sf_cy1]) h2
  simp only [Function.update_apply, sf_FA4]
  split_ifs <;> first | rfl | (exfalso; omega) | (rw [e0, f0, e1, f1, ← sf_cy1]; exact key)

-- segment 5
theorem sf_cs5 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA4 k α β) (sf_FB3 k α β) fx s) :
    sf_CI N A B x b (sf_FA5 k α β) (sf_FB3 k α β) fx
      (run ((List.range k).map (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))) s) := by
  subst hN
  have := sf_blk_asc (N := k + 4) (A := A) (B := B) (x := x) (b := b) (s := s)
    (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))
    (fun r j => if 1 ≤ j ∧ j ≤ r + 1 then xor (α (j + 1)) (sf_cy α β (j + 1)) else sf_FA4 k α β j)
    (fun _ => sf_FB3 k α β) (fun _ => fx) k
    (sf_ci_congr (fun j _ => by
        simp only [sf_FA4]; split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; rfl) | skip)
      (fun _ _ => rfl) rfl h) ?_
  · refine sf_ci_congr (fun j _ => ?_) (fun _ _ => rfl) rfl this
    simp only [sf_FA4, sf_FA5, sf_FA3]
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all
  intro r hr s' h'
  have := sf_ci_tofABA hi (r + 1) (r + 2) (r + 2) (by omega) (by omega) (by omega) (by omega) h'
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) rfl this
  have hA : sf_FA4 k α β (r + 2) = xor (α (r + 2)) (α (r + 3)) := by
    simp only [sf_FA4, sf_FA3]; split_ifs <;> first | rfl | (exfalso; omega)
  have hB : sf_FB3 k α β (r + 2) = xor (β (r + 2)) (α (r + 2)) := by
    simp only [sf_FB3]; split_ifs <;> first | rfl | (exfalso; omega)
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (subst_vars; rw [hA, hB]; exact sf_bool_chain _ _ _ _)

-- segment 6
theorem sf_cs6 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA5 k α β) (sf_FB3 k α β) fx s) :
    sf_CI N A B x b (sf_FA5 k α β) (sf_FB6 k α β) fx
      (run [QOp.cnot (A (k + 2)) (B (k + 3)), QOp.tof (A (k + 1)) (B (k + 2)) (B (k + 3))] s) := by
  subst hN
  have h1 := sf_ci_cnotAB hi (k + 2) (k + 3) (by omega) (by omega) h
  have h2 := sf_ci_tofABB hi (k + 1) (k + 2) (k + 3) (by omega) (by omega) (by omega) (by omega) h1
  have e1 : sf_FB3 k α β (k + 3) = β (k + 3) := by
    simp only [sf_FB3]; split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : sf_FA5 k α β (k + 2) = α (k + 2) := by
    simp only [sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have e3 : sf_FA5 k α β (k + 1) = xor (α (k + 2)) (sf_cy α β (k + 2)) := by
    simp only [sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have e4 : sf_FB3 k α β (k + 2) = xor (β (k + 2)) (α (k + 2)) := by
    simp only [sf_FB3]; split_ifs <;> first | rfl | (exfalso; omega)
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl h2
  simp only [Function.update_apply, sf_FB6]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (subst_vars; simp only [e1, e2, e3, e4]; exact sf_bool_top _ _ _ _)

-- segment 7
theorem sf_cs7 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA5 k α β) (sf_FB6 k α β) fx s) :
    sf_CI N A B x b (sf_FA5 k α β) (sf_FB7 k α β) fx
      (run ((List.range (k + 1)).map (fun i => QOp.x (B (i + 1)))) s) := by
  subst hN
  refine sf_blk_asc (fun i => QOp.x (B (i + 1))) (fun _ => sf_FA5 k α β)
    (fun r j => if 1 ≤ j ∧ j ≤ r then !(sf_FB6 k α β j) else sf_FB6 k α β j) (fun _ => fx) (k + 1)
    (sf_ci_congr (fun _ _ => rfl) (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega))
      rfl h) ?_
  intro r hr s' h'
  have := sf_ci_xB hi (r + 1) (by omega) h'
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 8
theorem sf_cs8 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA5 k α β) (sf_FB7 k α β) (fun _ => xor (α 1) (sf_cy α β 1)) s) :
    sf_CI N A B x b (sf_FA5 k α β) (sf_FB8 k α β) (fun _ => xor (α 1) (sf_cy α β 1))
      (run [QOp.cnot x (B 1)] s) := by
  subst hN
  have := sf_ci_cnotXB hi 1 (by omega) h
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply, sf_FB8]

-- segment 9
theorem sf_cs9 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA5 k α β) (sf_FB8 k α β) fx s) :
    sf_CI N A B x b (sf_FA5 k α β) (sf_FB9 k α β) fx
      (run ((List.range (k + 1)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 2)))) s) := by
  subst hN
  have := sf_blk_asc (N := k + 4) (A := A) (B := B) (x := x) (b := b) (s := s)
    (fun i => QOp.cnot (A (i + 1)) (B (i + 2))) (fun _ => sf_FA5 k α β)
    (fun r j => if 2 ≤ j ∧ j ≤ r + 1 then xor (sf_FB8 k α β j) (xor (α j) (sf_cy α β j))
      else sf_FB8 k α β j) (fun _ => fx) (k + 1)
    (sf_ci_congr (fun _ _ => rfl) (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega))
      rfl h) ?_
  · refine sf_ci_congr (fun _ _ => rfl) (fun j _ => ?_) rfl this
    simp only [sf_FB8, sf_FB7, sf_FB6, sf_FB3, sf_FB9]
    split_ifs <;> first | rfl | (exfalso; omega) |
      (subst_vars; first | exact sf_bool_negc _ _ _ | exact sf_bool_pos _ _ _ | simp [sf_cy0]) |
      (rcases (show j = 0 by omega) with rfl; simp [sf_cy0])
  intro r hr s' h'
  have := sf_ci_cnotAB hi (r + 1) (r + 2) (by omega) (by omega) h'
  have hA : sf_FA5 k α β (r + 1) = xor (α (r + 2)) (sf_cy α β (r + 2)) := by
    simp only [sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply, hA]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 10
theorem sf_cs10 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA5 k α β) (sf_FB9 k α β) fx s) :
    sf_CI N A B x b (sf_FA10 k α β) (sf_FB9 k α β) fx
      (run ((List.range k).map (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))).reverse s) := by
  subst hN
  have := sf_blk_desc (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))
    (fun r s' => sf_CI (k + 4) A B x b
      (fun j => if r + 2 ≤ j ∧ j ≤ k + 1 then xor (α j) (α (j + 1)) else sf_FA5 k α β j)
      (sf_FB9 k α β) fx s') k ?_ s
    (sf_ci_congr (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega)) (fun _ _ => rfl)
      rfl h)
  · refine sf_ci_congr (fun j _ => ?_) (fun _ _ => rfl) rfl this
    simp only [sf_FA10]
  intro r hr s' h'
  have := sf_ci_tofABA hi (r + 1) (r + 2) (r + 2) (by omega) (by omega) (by omega) (by omega) h'
  have hA : sf_FA5 k α β (r + 1) = xor (α (r + 2)) (sf_cy α β (r + 2)) := by
    simp only [sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have hA2 : sf_FA5 k α β (r + 2) = xor (α (r + 3)) (sf_cy α β (r + 3)) := by
    simp only [sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have hB : sf_FB9 k α β (r + 2) = !(xor (β (r + 2)) (sf_cy α β (r + 2))) := by
    simp only [sf_FB9]; split_ifs <;> first | rfl | (exfalso; omega)
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (subst_vars; rw [hA, hA2, hB]; exact sf_bool_unwind _ _ _ _)

theorem sf_bool_sbit (a b c : Bool) : xor (xor b c) a = xor (xor a b) c := by
  cases a <;> cases b <;> cases c <;> decide

-- segment 11
theorem sf_cs11 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA10 k α β) (sf_FB9 k α β) (fun _ => xor (α 1) (sf_cy α β 1)) s) :
    sf_CI N A B x b (sf_FA3 k α) (sf_FB9 k α β) (fun _ => α 1)
      (run [QOp.tof x (B 1) (A 1), QOp.tof (A 0) (B 0) x] s) := by
  subst hN
  have h1 := sf_ci_tofXBA hi 1 1 (by omega) (by omega) h
  have h2 := sf_ci_tofABX hi 0 0 (by omega) (by omega) h1
  have e1 : sf_FA10 k α β 1 = xor (α 2) (sf_cy α β 2) := by
    simp only [sf_FA10, sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : sf_FB9 k α β 1 = !(xor (β 1) (sf_cy α β 1)) := by
    simp only [sf_FB9]; split_ifs <;> first | rfl | (exfalso; omega)
  have e3 : sf_FA10 k α β 0 = α 0 := by
    simp only [sf_FA10, sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega)
  have e4 : sf_FB9 k α β 0 = β 0 := by
    simp only [sf_FB9]; split_ifs <;> first | (exfalso; omega) | simp [sf_cy0]
  have e5 : sf_FA3 k α 1 = xor (α 1) (α 2) := by simp [sf_FA3]
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) ?_ h2
  · simp only [Function.update_apply]
    split_ifs <;> first | (exfalso; omega) |
      (subst_vars; rw [e1, e2, e5]; exact sf_bool_unwind _ _ _ _) |
      (simp only [sf_FA10, sf_FA3, sf_FA5]; split_ifs <;> first | rfl | (exfalso; omega))
  · simp only [Function.update_self]
    have : sf_cy α β 1 = (α 0 && β 0) := sf_cy1 α β
    simp only [Function.update_apply, if_true, e1, e2, e3, e4, this]
    cases α 0 <;> cases β 0 <;> cases α 1 <;> simp

-- segment 12
theorem sf_cs12 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b (sf_FA3 k α) (sf_FB9 k α β) fx s) :
    sf_CI N A B x b α (sf_FB9 k α β) fx
      (run ((List.range (k + 1)).map (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))).reverse s) := by
  subst hN
  have := sf_blk_desc (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))
    (fun r s' => sf_CI (k + 4) A B x b
      (fun j => if r + 1 ≤ j ∧ j ≤ k + 1 then α j else sf_FA3 k α j)
      (sf_FB9 k α β) fx s') (k + 1) ?_ s
    (sf_ci_congr (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega)) (fun _ _ => rfl)
      rfl h)
  · refine sf_ci_congr (fun j _ => ?_) (fun _ _ => rfl) rfl this
    simp only [sf_FA3]
    split_ifs <;> first | rfl | (exfalso; omega)
  intro r hr s' h'
  have := sf_ci_cnotAA hi (r + 2) (r + 1) (by omega) (by omega) (by omega) h'
  refine sf_ci_congr (fun j hj => ?_) (fun _ _ => rfl) rfl this
  simp only [Function.update_apply, sf_FA3]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (subst_vars; cases α (r + 1) <;> cases α (r + 2) <;> rfl) | skip
  done

-- segment 13
theorem sf_cs13 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b α (sf_FB9 k α β) fx s) :
    sf_CI N A B x b α (sf_FB13 α β) fx
      (run ((List.range (k + 1)).map (fun i => QOp.x (B (i + 1)))) s) := by
  subst hN
  have := sf_blk_asc (N := k + 4) (A := A) (B := B) (x := x) (b := b) (s := s)
    (fun i => QOp.x (B (i + 1))) (fun _ => α)
    (fun r j => if 1 ≤ j ∧ j ≤ r then !(sf_FB9 k α β j) else sf_FB9 k α β j) (fun _ => fx) (k + 1)
    (sf_ci_congr (fun _ _ => rfl) (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega))
      rfl h) ?_
  · refine sf_ci_congr (fun _ _ => rfl) (fun j _ => ?_) rfl this
    simp only [sf_FB9, sf_FB13]
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  intro r hr s' h'
  have := sf_ci_xB hi (r + 1) (by omega) h'
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 14
theorem sf_cs14 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fb : ℕ → Bool)
    (h : sf_CI N A B x b α fb (fun _ => α 1) s) :
    sf_CI N A B x b α fb (fun _ => false) (run [QOp.cnot (A 1) x] s) := by
  subst hN
  have := sf_ci_cnotAX hi 1 (by omega) h
  exact sf_ci_congr (fun _ _ => rfl) (fun _ _ => rfl) (by simp) this

-- segment 15
theorem sf_cs15 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b α (sf_FB13 α β) fx s) :
    sf_CI N A B x b α (fun j => if j < k + 3 then xor (sf_FB13 α β j) (α j) else sf_FB13 α β j) fx
      (run ((List.range (k + 3)).map (fun i => QOp.cnot (A i) (B i))) s) := by
  subst hN
  refine sf_blk_asc (fun i => QOp.cnot (A i) (B i)) (fun _ => α)
    (fun r j => if j < r then xor (sf_FB13 α β j) (α j) else sf_FB13 α β j) (fun _ => fx) (k + 3)
    (sf_ci_congr (fun _ _ => rfl) (fun j _ => by split_ifs <;> first | rfl | (exfalso; omega))
      rfl h) ?_
  intro r hr s' h'
  have := sf_ci_cnotAB hi r r (by omega) (by omega) h'
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

-- segment 16
theorem sf_cs16 {N A B x b} {k : ℕ} {s : ModelBasis} (hN : N = k + 4) (hi : sf_CHyp N A B x)
    (α β : ℕ → Bool) (fx : ℕ → Bool)
    (h : sf_CI N A B x b α (fun j => if j < k + 3 then xor (sf_FB13 α β j) (α j) else sf_FB13 α β j)
      fx s) :
    sf_CI N A B x b α (sf_sbit α β) fx (run [QOp.cnot (A (k + 3)) (B (k + 3))] s) := by
  subst hN
  have := sf_ci_cnotAB hi (k + 3) (k + 3) (by omega) (by omega) h
  refine sf_ci_congr (fun _ _ => rfl) (fun j hj => ?_) rfl this
  simp only [Function.update_apply, sf_FB13, sf_sbit]
  split_ifs <;> first | (exfalso; omega) | exact sf_bool_sbit _ _ _ |
    (subst_vars; exact sf_bool_sbit _ _ _)

theorem sf_BL_cucBig (k : ℕ) (A B : ℕ → ℕ) (x : ℕ) (s : ModelBasis) (hD : sf_Dist A B (k + 4))
    (hxA : ∀ i < k + 4, x ≠ A i) (hxB : ∀ i < k + 4, x ≠ B i) (hx : s x = false) :
    (∀ i < k + 4, run (cucBig k A B x) s (B i) =
      sf_sbit (fun i => s (A i)) (fun i => s (B i)) i) ∧
    (∀ q, (∀ i < k + 4, q ≠ B i) → run (cucBig k A B x) s q = s q) := by
  have hi := sf_CHyp_of (k + 4) A B x hD hxA hxB
  have h0 := sf_ci_init (N := k + 4) (A := A) (B := B) (x := x) (b := s) (fun i => s (A i))
    (fun i => s (B i)) (fun _ => false) hx.symm (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 := sf_cs1 (k := k) rfl hi _ _ _ h0
  have h2 := sf_cs2 (k := k) rfl hi _ _ h1
  have h3 := sf_cs3 (k := k) rfl hi _ _ _ h2
  have h4 := sf_cs4 (k := k) rfl hi _ _ h3
  have h5 := sf_cs5 (k := k) rfl hi _ _ _ h4
  have h6 := sf_cs6 (k := k) rfl hi _ _ _ h5
  have h7 := sf_cs7 (k := k) rfl hi _ _ _ h6
  have h8 := sf_cs8 (k := k) rfl hi _ _ h7
  have h9 := sf_cs9 (k := k) rfl hi _ _ _ h8
  have h10 := sf_cs10 (k := k) rfl hi _ _ _ h9
  have h11 := sf_cs11 (k := k) rfl hi _ _ h10
  have h12 := sf_cs12 (k := k) rfl hi _ _ _ h11
  have h13 := sf_cs13 (k := k) rfl hi _ _ _ h12
  have h14 := sf_cs14 (k := k) rfl hi _ (fun i => s (B i)) _ h13
  have h15 := sf_cs15 (k := k) rfl hi _ _ _ h14
  have h16 := sf_cs16 (k := k) rfl hi _ _ _ h15
  have := sf_ci_BL h16 (fun _ _ => rfl) hx.symm
  simpa only [cucBig, sf_run_append] using this
-- END sf_BL_cucBig

/-- The bit-level characterization `BL_cuc(w)` of the sketch. -/
-- BEGIN sf_BL_cuc
theorem sf_BL_cuc (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) (s : ModelBasis) (hw : 2 ≤ w)
    (hD : sf_Dist A B w) (hxA : ∀ i < w, x ≠ A i) (hxB : ∀ i < w, x ≠ B i) (hx : s x = false) :
    (∀ i < w, run (cuccaroAdd w A B x) s (B i) =
      sf_sbit (fun i => s (A i)) (fun i => s (B i)) i) ∧
    (∀ q, (∀ i < w, q ≠ B i) → run (cuccaroAdd w A B x) s q = s q) := by
  match w, hw with
  | 2, _ => exact sf_BL_cuc2 A B s hD
  | 3, _ => exact sf_BL_cuc3 A B x s hD hxA hxB hx
  | k + 4, _ => exact sf_BL_cucBig k A B x s hD hxA hxB hx
-- END sf_BL_cuc

/-! ## N5  C1 -/

-- BEGIN cuccaro_add
theorem cuccaro_add : cuccaroAddStmt := by
  intro a b x s hl h2 hn hx
  obtain ⟨hdist, hxa, hxb, hbn⟩ := sf_cuc_layout a b x hl hn
  obtain ⟨hB, hout⟩ := sf_BL_cuc b.length (sf_at a) (sf_at b) x s h2 hdist hxa hxb hx
  exact sf_stream_readout a b s _ hl hbn hB
    (fun q hq => hout q (fun i hi e => hq (e ▸ sf_at_mem b i hi)))
-- END cuccaro_add

/-! ## N6  Inverse transfer -/

/-- If a list adds `a` into `b` on every state of a class `Q` closed under rewriting `b`, then
its reverse subtracts. -/
-- BEGIN sf_inv_transfer
theorem sf_inv_transfer (L : List QOp) (a b : List ℕ) (Q : ModelBasis → Prop)
    (hb : b.Nodup) (hab : ∀ q ∈ a, q ∉ b)
    (hQ : ∀ t v, Q t → Q (writeList b v t))
    (hL : ∀ t, Q t →
      run L t = writeList b ((toNatList a t + toNatList b t) % 2 ^ b.length) t)
    (s : ModelBasis) (hs : Q s) :
    run (inv L) s =
      writeList b ((toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) %
        2 ^ b.length) s := by
  set n := b.length with hn
  set m := 2 ^ n with hm
  have hmpos : 0 < m := by positivity
  set v := (toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) % 2 ^ b.length with hv
  have hvlt : v < m := Nat.mod_lt _ hmpos
  have hQt : Q (writeList b v s) := hQ _ _ hs
  have h1 : toNatList a (writeList b v s) = toNatList a s :=
    sf_toNatList_writeList_of_disjoint b a hab v s
  have h2 : toNatList b (writeList b v s) = v := by
    rw [sf_toNatList_writeList b hb]; exact Nat.mod_eq_of_lt hvlt
  have h3 := hL _ hQt
  rw [h1, h2] at h3
  have hB : toNatList b s < m := toNatList_lt b s
  have h4 : (toNatList a s + v) % m = toNatList b s := by
    have hA' : toNatList a s % m < m := Nat.mod_lt _ hmpos
    have hdm := Nat.div_add_mod (toNatList a s) m
    generalize toNatList a s % m = A' at *
    generalize toNatList a s / m = q at *
    generalize toNatList b s = B at *
    have hvv : v = (B + (m - A')) % m := hv
    have : (toNatList a s + v) % m = (m * q + A' + (B + (m - A'))) % m := by
      rw [← hdm, Nat.add_mod, hvv, Nat.mod_mod, ← Nat.add_mod]
    rw [this]
    have e : m * q + A' + (B + (m - A')) = B + m * (q + 1) := by
      rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hB
  rw [h4, sf_writeList_writeList, sf_writeList_toNatList b hb] at h3
  have h5 : run (inv L) s = run (inv L) (run L (writeList b v s)) := by rw [h3]
  rw [h5, sf_run_inv_run]
-- END sf_inv_transfer

/-! ## N7  C1b and C1n -/

-- BEGIN cuccaro_sub
theorem cuccaro_sub : cuccaroSubStmt := by
  intro a b x s hl h2 hn hx
  have hn' := List.nodup_append.1 hn
  have hn'' := List.nodup_append.1 hn'.1
  have hxb : x ∉ b := fun h => hn'.2.2 x (List.mem_append_right _ h) x (List.mem_singleton_self x) rfl
  refine sf_inv_transfer (cuccaroAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) a b
    (fun t => t x = false) hn''.2.1 (fun q hq hqb => hn''.2.2 q hq q hqb rfl) ?_ ?_ s hx
  · intro t v ht
    rw [sf_writeList_of_not_mem b v t x hxb]; exact ht
  · intro t ht
    exact cuccaro_add a b x t hl h2 hn ht
-- END cuccaro_sub

-- BEGIN cuccaro_dirty_ancilla
theorem cuccaro_dirty_ancilla : cuccaroDirtyAncillaStmt := by
  refine ⟨[0,1,2], [3,4,5], 6, fun q => decide (q = 6), rfl, by decide, by decide, by simp, ?_⟩
  intro h
  have h4 := congrFun h 4
  revert h4
  decide
-- END cuccaro_dirty_ancilla

/-! ## N8  Gidney stream theorem -/

/-- The stage state of the Gidney adder with `r` backward rounds still pending: `α`, `β` are
the input streams, `b` the input state (for the frame). -/
def sf_gidSt (A B C : ℕ → ℕ) (k r : ℕ) (α β : ℕ → Bool) (b s : ModelBasis) : Prop :=
  s (A 0) = α 0 ∧ s (B 0) = β 0 ∧
  (∀ i < r, s (A (i + 1)) = xor (α (i + 1)) (sf_cy α β (i + 1)) ∧
            s (B (i + 1)) = xor (β (i + 1)) (sf_cy α β (i + 1))) ∧
  (∀ i, i ≤ r → s (C (i + 1)) = sf_cy α β (i + 1)) ∧
  (∀ j, r + 1 ≤ j → j ≤ k + 1 → s (A j) = α j ∧ s (B j) = sf_sbit α β j) ∧
  (∀ i, r < i → i < k + 1 → s (C (i + 1)) = false) ∧
  (∀ q, (∀ i < k + 2, q ≠ A i ∧ q ≠ B i) → (∀ i < k + 1, q ≠ C (i + 1)) → s q = b q)

/-- Forward half, partial: after the first AND and `j ≤ k` forward rounds. -/
-- BEGIN sf_gid_fwd
theorem sf_gid_nes (k : ℕ) (A B C : ℕ → ℕ) (hL : Layout (k + 2) A B C) :
    (∀ m n, m < k + 2 → n < k + 2 → m ≠ n → A m ≠ A n) ∧
    (∀ m n, m < k + 2 → n < k + 2 → m ≠ n → B m ≠ B n) ∧
    (∀ m n, 1 ≤ m → m ≤ k + 1 → 1 ≤ n → n ≤ k + 1 → m ≠ n → C m ≠ C n) ∧
    (∀ m n, m < k + 2 → n < k + 2 → A m ≠ B n) ∧
    (∀ m n, m < k + 2 → n < k + 2 → B m ≠ A n) ∧
    (∀ m n, m < k + 2 → 1 ≤ n → n ≤ k + 1 → A m ≠ C n) ∧
    (∀ m n, m < k + 2 → 1 ≤ n → n ≤ k + 1 → C n ≠ A m) ∧
    (∀ m n, m < k + 2 → 1 ≤ n → n ≤ k + 1 → B m ≠ C n) ∧
    (∀ m n, m < k + 2 → 1 ≤ n → n ≤ k + 1 → C n ≠ B m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
  refine ⟨fun m n hm hn hne e => hne (h1 m hm n hn e), fun m n hm hn hne e => hne (h2 m hm n hn e),
    fun m n hm1 hm2 hn1 hn2 hne e => ?_, fun m n hm hn => h4 m hm n hn,
    fun m n hm hn => (h4 n hn m hm).symm, fun m n hm hn1 hn2 => ?_,
    fun m n hm hn1 hn2 => ?_, fun m n hm hn1 hn2 => ?_, fun m n hm hn1 hn2 => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact hne (by rw [h3 m' (by omega) n' (by omega) e])
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact h5 m hm n' (by omega)
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact (h5 m hm n' (by omega)).symm
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact h6 m hm n' (by omega)
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact (h6 m hm n' (by omega)).symm

set_option hygiene false in
/-- Discharges wire-distinctness side goals from the `sf_gid_nes` facts in context. -/
macro "wne" : tactic => `(tactic| first
  | exact nAA _ _ (by omega) (by omega) (by omega)
  | exact nBB _ _ (by omega) (by omega) (by omega)
  | exact nCC _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact nAB _ _ (by omega) (by omega)
  | exact nBA _ _ (by omega) (by omega)
  | exact nAC _ _ (by omega) (by omega) (by omega)
  | exact nCA _ _ (by omega) (by omega) (by omega)
  | exact nBC _ _ (by omega) (by omega) (by omega)
  | exact nCB _ _ (by omega) (by omega) (by omega))

theorem sf_gid_round_fwd (p q r u : ℕ) (hpq : p ≠ q) (hpr : p ≠ r) (hpu : p ≠ u) (hqr : q ≠ r)
    (hqu : q ≠ u) (hru : r ≠ u) (s t : ModelBasis)
    (ht : t = run [QOp.cnot r p, QOp.cnot r q, QOp.tof p q u, QOp.cnot r u] s)
    (hu : s u = false) :
    t p = xor (s p) (s r) ∧ t q = xor (s q) (s r) ∧ t u = sf_maj (s p) (s q) (s r) ∧
    ∀ x, x ≠ p → x ≠ q → x ≠ u → t x = s x := by
  subst ht
  simp only [sf_run_cons, sf_run_nil]
  rw [sf_apply_cnot_of_ne r p hpr.symm, sf_apply_cnot_of_ne r q hqr.symm,
    sf_apply_tof_of_ne p q u hpq hpu hqu, sf_apply_cnot_of_ne r u hru]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
      hqr.symm, hqu.symm, hru, hru.symm]
  · simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
      hqr.symm, hqu.symm, hru, hru.symm]
  · rw [← sf_bid_gid]
    simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
      hqr.symm, hqu.symm, hru, hru.symm, hu]
  · intro x h1 h2 h3
    simp [Function.update_apply, h1, h2, h3]

theorem sf_gid_fwd_gen (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, b (C (i + 1)) = false) (α β : ℕ → Bool)
    (hα : ∀ i, α i = b (A i)) (hβ : ∀ i, β i = b (B i)) :
    ∀ j, j ≤ k → ∀ s' : ModelBasis,
      s' = run ([QOp.tof (A 0) (B 0) (C 1)] ++ (List.range j).flatMap (gidFwd A B C)) b →
      (s' (A 0) = α 0 ∧ s' (B 0) = β 0) ∧
      (∀ i < j, s' (A (i + 1)) = xor (α (i + 1)) (sf_cy α β (i + 1)) ∧
                s' (B (i + 1)) = xor (β (i + 1)) (sf_cy α β (i + 1))) ∧
      (∀ i, i ≤ j → s' (C (i + 1)) = sf_cy α β (i + 1)) ∧
      (∀ q, (∀ i ≤ j, q ≠ A i ∧ q ≠ B i ∧ q ≠ C (i + 1)) → s' q = b q) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  intro jj
  induction jj with
  | zero =>
    intro _ s' hs
    have e : s' = Function.update b (C 1) (xor (b (C 1)) (b (A 0) && b (B 0))) := by
      rw [hs]
      simp only [List.range_zero, List.flatMap_nil, List.append_nil]
      rw [sf_run_cons, sf_apply_tof_of_ne _ _ _ (by wne) (by wne) (by wne)]; rfl
    have hc0 := hc 0 (by omega)
    have hcy : sf_cy α β 1 = (α 0 && β 0) := by
      simp [sf_cy, sf_maj]
    refine ⟨⟨?_, ?_⟩, fun i hi => absurd hi (by omega), fun i hi => ?_, fun q hq => ?_⟩
    · rw [e, Function.update_of_ne (by wne), hα]
    · rw [e, Function.update_of_ne (by wne), hβ]
    · obtain rfl : i = 0 := by omega
      rw [e, Function.update_self, hcy, hc0, hα, hβ]; simp
    · rw [e, Function.update_of_ne]
      exact (hq 0 le_rfl).2.2
  | succ j ih =>
    intro hj s' hs
    obtain ⟨⟨h0A, h0B⟩, hAB, hC, hfr⟩ := ih (by omega) _ rfl
    set s0 := run ([QOp.tof (A 0) (B 0) (C 1)] ++ (List.range j).flatMap (gidFwd A B C)) b
      with hs0
    have hs' : s' = run (gidFwd A B C j) s0 := by
      rw [hs, List.range_succ, List.flatMap_append, ← List.append_assoc, sf_run_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hs0]
    have f1 : s0 (C (j + 1)) = sf_cy α β (j + 1) := hC j le_rfl
    have f2 : s0 (A (j + 1)) = α (j + 1) := by
      rw [hfr _ (fun i hi => ⟨by wne, by wne, by wne⟩), hα]
    have f3 : s0 (B (j + 1)) = β (j + 1) := by
      rw [hfr _ (fun i hi => ⟨by wne, by wne, by wne⟩), hβ]
    have f4 : s0 (C (j + 2)) = false := by
      rw [hfr _ (fun i hi => ⟨by wne, by wne, by wne⟩)]
      exact hc (j + 1) (by omega)
    obtain ⟨tA, tB, tC, hother⟩ := sf_gid_round_fwd (A (j + 1)) (B (j + 1)) (C (j + 1))
      (C (j + 2)) (by wne) (by wne) (by wne) (by wne) (by wne) (by wne) s0 s' hs' f4
    have hA' : s' (A (j + 1)) = xor (α (j + 1)) (sf_cy α β (j + 1)) := by
      rw [tA, f2, f1]
    have hB' : s' (B (j + 1)) = xor (β (j + 1)) (sf_cy α β (j + 1)) := by
      rw [tB, f3, f1]
    have hC' : s' (C (j + 2)) = sf_cy α β (j + 2) := by
      rw [tC, f2, f3, f1]; exact (sf_cy_succ α β (j + 1)).symm
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_, fun i hi => ?_, fun q hq => ?_⟩
    · rw [hother _ (by wne) (by wne) (by wne)]; exact h0A
    · rw [hother _ (by wne) (by wne) (by wne)]; exact h0B
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [hother _ (by wne) (by wne) (by wne), hother _ (by wne) (by wne) (by wne)]
        exact hAB i h
      · subst h; exact ⟨hA', hB'⟩
    · rcases Nat.lt_or_ge i (j + 1) with h | h
      · rw [hother _ (by wne) (by wne) (by wne)]; exact hC i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact hC'
    · rw [hother _ (hq (j + 1) le_rfl).1 (hq (j + 1) le_rfl).2.1 (hq (j + 1) le_rfl).2.2]
      exact hfr q (fun i hi => hq i (by omega))
theorem sf_gid_fwd (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, b (C (i + 1)) = false) (j : ℕ) (hj : j ≤ k) :
    let α : ℕ → Bool := fun i => b (A i)
    let β : ℕ → Bool := fun i => b (B i)
    let s' := run ([QOp.tof (A 0) (B 0) (C 1)] ++ (List.range j).flatMap (gidFwd A B C)) b
    (s' (A 0) = α 0 ∧ s' (B 0) = β 0) ∧
    (∀ i < j, s' (A (i + 1)) = xor (α (i + 1)) (sf_cy α β (i + 1)) ∧
              s' (B (i + 1)) = xor (β (i + 1)) (sf_cy α β (i + 1))) ∧
    (∀ i, i ≤ j → s' (C (i + 1)) = sf_cy α β (i + 1)) ∧
    (∀ q, (∀ i ≤ j, q ≠ A i ∧ q ≠ B i ∧ q ≠ C (i + 1)) → s' q = b q) := by
  intro α β s'
  exact sf_gid_fwd_gen k A B C b hL hc α β (fun _ => rfl) (fun _ => rfl) j hj s' rfl
-- END sf_gid_fwd

/-- The head (forward half and the top sum bit) reaches the stage state with `k` rounds pending. -/
-- BEGIN sf_gid_head
theorem sf_gid_head_gen (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (α β : ℕ → Bool)
    (hα : ∀ i, α i = b (A i)) (hβ : ∀ i, β i = b (B i)) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, b (C (i + 1)) = false) :
    sf_gidSt A B C k k α β b (run (gidHead k A B C) b) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  obtain ⟨⟨h0A, h0B⟩, hAB, hC, hfr⟩ := sf_gid_fwd_gen k A B C b hL hc α β hα hβ k le_rfl _ rfl
  set s1 := run ([QOp.tof (A 0) (B 0) (C 1)] ++ (List.range k).flatMap (gidFwd A B C)) b
    with hs1
  have hAB1 : A (k + 1) ≠ B (k + 1) := by wne
  have e : run (gidHead k A B C) b = Function.update s1 (B (k + 1))
      (xor (xor (s1 (B (k + 1))) (s1 (C (k + 1)))) (s1 (A (k + 1)))) := by
    unfold gidHead
    rw [sf_run_append, ← hs1]
    simp only [sf_run_cons, sf_run_nil]
    rw [sf_apply_cnot_of_ne _ _ (by wne), sf_apply_cnot_of_ne _ _ (by wne),
      Function.update_of_ne hAB1, Function.update_self, Function.update_idem]
  have fA : s1 (A (k + 1)) = α (k + 1) := by
    rw [hfr _ (fun i hi => ⟨by wne, by wne, by wne⟩), hα]
  have fB : s1 (B (k + 1)) = β (k + 1) := by
    rw [hfr _ (fun i hi => ⟨by wne, by wne, by wne⟩), hβ]
  have fC : s1 (C (k + 1)) = sf_cy α β (k + 1) := hC k le_rfl
  have hs2B : run (gidHead k A B C) b (B (k + 1)) = sf_sbit α β (k + 1) := by
    rw [e, Function.update_self, fB, fC, fA]
    simp only [sf_sbit]
    generalize α (k + 1) = x
    generalize β (k + 1) = y
    generalize sf_cy α β (k + 1) = z
    cases x <;> cases y <;> cases z <;> rfl
  have hO : ∀ q, q ≠ B (k + 1) → run (gidHead k A B C) b q = s1 q := by
    intro q hq; rw [e, Function.update_of_ne hq]
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j hj1 hj2 => ?_, fun i hi1 hi2 => ?_,
    fun q hq1 hq2 => ?_⟩
  · rw [hO _ (by wne)]; exact h0A
  · rw [hO _ (by wne)]; exact h0B
  · rw [hO _ (by wne), hO _ (by wne)]; exact hAB i hi
  · rw [hO _ (by wne)]; exact hC i hi
  · obtain rfl : j = k + 1 := by omega
    exact ⟨by rw [hO _ (by wne), fA], hs2B⟩
  · omega
  · rw [hO q (hq1 (k + 1) (by omega)).2]
    exact hfr q (fun i hi => ⟨(hq1 i (by omega)).1, (hq1 i (by omega)).2, hq2 i (by omega)⟩)
theorem sf_gid_head (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, b (C (i + 1)) = false) :
    sf_gidSt A B C k k (fun i => b (A i)) (fun i => b (B i)) b (run (gidHead k A B C) b) := by
  exact sf_gid_head_gen k A B C b _ _ (fun _ => rfl) (fun _ => rfl) hL hc
-- END sf_gid_head

/-- Backward half, descending induction on the number `r` of pending rounds; quantified over
every state of the stage (the all-`s` form used by the measured induction). -/
-- BEGIN sf_gid_bwd
theorem sf_gid_round_bwd (p q r u : ℕ) (hpq : p ≠ q) (hpr : p ≠ r) (hpu : p ≠ u) (hqr : q ≠ r)
    (hqu : q ≠ u) (hru : r ≠ u) (s t : ModelBasis)
    (ht : t = run [QOp.cnot r u, QOp.tof p q u, QOp.cnot r q, QOp.cnot p q, QOp.cnot r p] s)
    (a b c : Bool) (hp : s p = xor a c) (hq : s q = xor b c) (hr : s r = c)
    (hu : s u = sf_maj a b c) :
    t p = a ∧ t q = xor (xor a b) c ∧ t u = false ∧
    ∀ x, x ≠ p → x ≠ q → x ≠ u → t x = s x := by
  subst ht
  simp only [sf_run_cons, sf_run_nil]
  rw [sf_apply_cnot_of_ne r u hru, sf_apply_tof_of_ne p q u hpq hpu hqu,
    sf_apply_cnot_of_ne r q hqr.symm, sf_apply_cnot_of_ne p q hpq,
    sf_apply_cnot_of_ne r p hpr.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases a <;> cases b <;> cases c <;>
      simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
        hqr.symm, hqu.symm, hru, hru.symm, hp, hq, hr, hu, sf_maj]
  · cases a <;> cases b <;> cases c <;>
      simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
        hqr.symm, hqu.symm, hru, hru.symm, hp, hq, hr, hu, sf_maj]
  · cases a <;> cases b <;> cases c <;>
      simp [Function.update_apply, hpq, hpr, hpu, hpq.symm, hpr.symm, hpu.symm, hqr, hqu,
        hqr.symm, hqu.symm, hru, hru.symm, hp, hq, hr, hu, sf_maj]
  · intro x h1 h2 h3
    simp [Function.update_apply, h1, h2, h3]
theorem sf_gid_bwd (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (α β : ℕ → Bool)
    (hL : Layout (k + 2) A B C) (r : ℕ) (hr : r ≤ k) (s : ModelBasis)
    (hs : sf_gidSt A B C k r α β b s) :
    sf_gidSt A B C k 0 α β b (run ((List.range r).reverse.flatMap (gidBwd A B C)) s) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  revert hr s
  induction r with
  | zero =>
    intro _ s hs
    first | exact hs | simpa [sf_run_nil] using hs
  | succ r ih =>
    intro hr s hs
    obtain ⟨hA0, hB0, hAB, hC, hR, hZ, hF⟩ := hs
    have fA := (hAB r (by omega)).1
    have fB := (hAB r (by omega)).2
    have fC1 := hC r (by omega)
    have fC2 : s (C (r + 2)) = sf_maj (α (r + 1)) (β (r + 1)) (sf_cy α β (r + 1)) := by
      rw [← sf_cy_succ]; exact hC (r + 1) le_rfl
    obtain ⟨tA, tB, tC, tO⟩ := sf_gid_round_bwd (A (r + 1)) (B (r + 1)) (C (r + 1)) (C (r + 2))
      (by wne) (by wne) (by wne) (by wne) (by wne) (by wne) s (run (gidBwd A B C r) s) rfl
      (α (r + 1)) (β (r + 1)) (sf_cy α β (r + 1)) fA fB fC1 fC2
    have e : ((List.range (r + 1)).reverse.flatMap (gidBwd A B C)) =
        gidBwd A B C r ++ (List.range r).reverse.flatMap (gidBwd A B C) := by
      rw [List.range_succ, List.reverse_append]; simp
    rw [e, sf_run_append]
    refine ih (by omega) _ ?_
    refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j hj1 hj2 => ?_, fun i hi1 hi2 => ?_,
      fun q hq1 hq2 => ?_⟩
    · rw [tO _ (by wne) (by wne) (by wne)]; exact hA0
    · rw [tO _ (by wne) (by wne) (by wne)]; exact hB0
    · rw [tO _ (by wne) (by wne) (by wne), tO _ (by wne) (by wne) (by wne)]
      exact hAB i (by omega)
    · rw [tO _ (by wne) (by wne) (by wne)]; exact hC i (by omega)
    · by_cases h : j = r + 1
      · subst h; exact ⟨tA, by rw [tB]; rfl⟩
      · rw [tO _ (by wne) (by wne) (by wne), tO _ (by wne) (by wne) (by wne)]
        exact hR j (by omega) hj2
    · by_cases h : i = r + 1
      · subst h; exact tC
      · rw [tO _ (by wne) (by wne) (by wne)]; exact hZ i (by omega) hi2
    · rw [tO q (hq1 (r + 1) (by omega)).1 (hq1 (r + 1) (by omega)).2 (hq2 (r + 1) (by omega))]
      exact hF q hq1 hq2
-- END sf_gid_bwd

/-- Tail: the last AND clears `C 1` and the last CNOT writes the lowest sum bit. -/
-- BEGIN sf_gid_tail
theorem sf_gid_tail (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (α β : ℕ → Bool)
    (hL : Layout (k + 2) A B C) (hc : ∀ i < k + 1, b (C (i + 1)) = false)
    (hα : ∀ i < k + 2, α i = b (A i)) (s : ModelBasis)
    (hs : sf_gidSt A B C k 0 α β b s) :
    (∀ i < k + 2, run [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)] s (B i) =
      sf_sbit α β i) ∧
    (∀ q, (∀ i < k + 2, q ≠ B i) →
      run [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)] s q = b q) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  obtain ⟨hA0, hB0, hAB, hC, hR, hZ, hF⟩ := hs
  have hc1 : s (C 1) = (α 0 && β 0) := by
    rw [hC 0 le_rfl]; simp [sf_cy, sf_maj]
  have h1 : B 0 ≠ C 1 := by wne
  have h2 : A 0 ≠ C 1 := by wne
  have ht : run [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)] s =
      Function.update (Function.update s (C 1) false) (B 0) (xor (β 0) (α 0)) := by
    rw [sf_run_cons, sf_run_cons, sf_run_nil,
      sf_apply_tof_of_ne _ _ _ (by wne) (by wne) (by wne), sf_apply_cnot_of_ne _ _ (by wne),
      Function.update_of_ne h1, Function.update_of_ne h2, hA0, hB0, hc1]
    simp
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · rw [ht]
    by_cases h0 : i = 0
    · subst h0
      rw [Function.update_self]
      simp only [sf_sbit, sf_cy]
      generalize α 0 = x
      generalize β 0 = y
      cases x <;> cases y <;> rfl
    · rw [Function.update_of_ne (by wne), Function.update_of_ne (by wne)]
      exact (hR i (by omega) (by omega)).2
  · rw [ht]
    by_cases hq1 : q = C 1
    · subst hq1
      rw [Function.update_of_ne (Ne.symm h1), Function.update_self]
      exact (hc 0 (by omega)).symm
    · rw [Function.update_of_ne (hq 0 (by omega)), Function.update_of_ne hq1]
      by_cases hqA : ∃ i, i < k + 2 ∧ q = A i
      · obtain ⟨i, hi, rfl⟩ := hqA
        by_cases h0 : i = 0
        · subst h0; rw [hA0, hα 0 (by omega)]
        · rw [(hR i (by omega) (by omega)).1, hα i hi]
      · by_cases hqC : ∃ i, i < k + 1 ∧ q = C (i + 1)
        · obtain ⟨i, hi, rfl⟩ := hqC
          have hi0 : i ≠ 0 := fun h => hq1 (by rw [h])
          rw [hZ i (by omega) hi, hc i hi]
        · exact hF q (fun i hi => ⟨fun e => hqA ⟨i, hi, e⟩, hq i hi⟩)
            (fun i hi e => hqC ⟨i, hi, e⟩)
-- END sf_gid_tail

/-- `BL_gid`: the bit-level characterization of `gidBig`. -/
-- BEGIN sf_BL_gid
theorem sf_BL_gid (k : ℕ) (A B C : ℕ → ℕ) (s : ModelBasis) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, s (C (i + 1)) = false) :
    (∀ i < k + 2, run (gidBig k A B C) s (B i) =
      sf_sbit (fun i => s (A i)) (fun i => s (B i)) i) ∧
    (∀ q, (∀ i < k + 2, q ≠ B i) → run (gidBig k A B C) s q = s q) := by
  have hh := sf_gid_head k A B C s hL hc
  have hb := sf_gid_bwd k A B C s (fun i => s (A i)) (fun i => s (B i)) hL k le_rfl _ hh
  have ht := sf_gid_tail k A B C s (fun i => s (A i)) (fun i => s (B i)) hL hc
    (fun i _ => rfl) _ hb
  unfold gidBig
  rw [sf_run_append, sf_run_append]
  exact ht
-- END sf_BL_gid

/-! ## N9  C2 and C2b -/

-- BEGIN gidney_add
theorem gidney_add : gidneyAddStmt := by
  intro a b c s hl h2 hcl hn hz
  obtain ⟨hL, hbn⟩ := sf_layout_of_nodup a b c hl hcl hn
  obtain ⟨k, hk⟩ : ∃ k, b.length = k + 2 := ⟨b.length - 2, by omega⟩
  have hL' : Layout (k + 2) (sf_at a) (sf_at b) (fun i => c.getD (i - 1) 0) := by
    rw [hk] at hL; exact hL
  have hcm : ∀ i < k + 1, c.getD i 0 ∈ c := fun i hi => by
    have : i < c.length := by omega
    have e : c.getD i 0 = c[i] := by simp [List.getElem?_eq_getElem this]
    rw [e]; exact List.getElem_mem _
  have hc' : ∀ i < k + 1, s ((fun i => c.getD (i - 1) 0) (i + 1)) = false := fun i hi => by
    simp only [Nat.add_sub_cancel]; exact hz _ (hcm i hi)
  have BL := sf_BL_gid k (sf_at a) (sf_at b) (fun i => c.getD (i - 1) 0) s hL' hc'
  have e : gidneyAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
      (fun i => c.getD (i - 1) 0) =
      gidBig k (sf_at a) (sf_at b) (fun i => c.getD (i - 1) 0) := by
    rw [hk]; rfl
  rw [e]
  exact sf_stream_readout a b s _ hl hbn (fun i hi => BL.1 i (by omega))
    (fun q hq => BL.2 q (fun i hi e => hq (e ▸ sf_at_mem b i (by omega))))
-- END gidney_add

-- BEGIN gidney_sub
theorem gidney_sub : gidneySubStmt := by
  intro a b c s hl h2 hcl hn hz
  have hn' := List.nodup_append.1 hn
  have hn'' := List.nodup_append.1 hn'.1
  refine sf_inv_transfer (gidneyAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
    (fun i => c.getD (i - 1) 0)) a b (fun t => ∀ q ∈ c, t q = false) hn''.2.1
    (fun q hq hqb => hn''.2.2 q hq q hqb rfl) ?_ ?_ s hz
  · intro t v ht q hq
    rw [sf_writeList_of_not_mem b v t q (fun hqb => hn'.2.2 q (List.mem_append_right _ hqb) q hq rfl)]
    exact ht q hq
  · intro t ht
    exact gidney_add a b c t hl h2 hcl hn ht
-- END gidney_sub

/-! ## N10  Measured-step lemmas -/

section Measured

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Leaf invariant: `n` leaves, each carrying `z • |y⟩` (membership, not list shape). -/
def sf_LeafInv (qs : QSemantics) (n : ℕ) (z : ℂ) (y : qs.Basis) (L : Branch qs) : Prop :=
  L.length = n ∧ ∀ l ∈ L, l.st = z • qs.ket y

/-- Every leaf of `evalChX` is computed independently. -/
-- BEGIN sf_evalChX_singleton
theorem sf_evalChX_singleton (g : Shor.VE2.MLowGateX) (L : Branch qs) :
    evalChX g L = L.flatMap (fun l => evalChX g [l]) := by
  induction g generalizing L with
  | unitary u => simp [evalChX, List.map_eq_flatMap]
  | seq a c iha ihc =>
    rw [evalChX, ihc (evalChX a L), iha L]
    simp only [List.flatMap_assoc]
    congr 1
    funext l
    rw [evalChX, ihc (evalChX a [l])]
  | measureReset q => simp [evalChX]
  | ffPhase q j => simp [evalChX, List.map_eq_flatMap]
  | ffLow f => simp [evalChX, List.map_eq_flatMap]
-- END sf_evalChX_singleton

/-- (a) A `toLow` block acts on a leaf `z • |y⟩` by `runQ`. -/
-- BEGIN sf_leaf_unitary
theorem sf_leaf_unitary (ops : List QOp) (l : Leaf qs) (z : ℂ) (y : qs.Basis)
    (hl : l.st = z • qs.ket y) :
    evalChX (.unitary (toLow ops)) [l] = [{ l with st := z • qs.ket (runQ ops y) }] := by
  simp [evalChX, hl, LowerGateClass.evalL_smul, evalL_toLow_ket]
-- END sf_leaf_unitary

/-- (b) `H t ; measureReset t` on a leaf `z • |y⟩`: two leaves, outcome `0` and outcome `1` (with
the sign `(-1)^{bit t y}`), both on `|y|_{t := 0}⟩`. -/
-- BEGIN sf_leaf_measure
theorem sf_leaf_measure (t : ℕ) (l : Leaf qs) (z : ℂ) (y : qs.Basis)
    (hl : l.st = z • qs.ket y) :
    evalChX (.seq (.unitary (.H t)) (.measureReset t)) [l] =
      [⟨l.w, l.rcd ++ [false],
          (((1 : ℂ) / Real.sqrt (2 : ℝ)) * z) • qs.ket (RegEncoding.writeNat (qubitReg t) 0 y)⟩,
       ⟨l.w, l.rcd ++ [true],
          (((1 : ℂ) / Real.sqrt (2 : ℝ)) * (if RegEncoding.bit t y then -z else z)) •
            qs.ket (RegEncoding.writeNat (qubitReg t) 0 y)⟩] := by
  have hH : LowerGateClass.evalL (LowGate.H t) l.st =
      (1 / Real.sqrt (2 : ℝ) : ℂ) • (z • qs.ket (DirtyToffoli.wset t false y) +
        (z * (if RegEncoding.bit t y then (-1 : ℂ) else 1)) •
          qs.ket (DirtyToffoli.wset t true y)) := by
    rw [hl, LowerGateClass.evalL_smul, DirtyToffoli.evalL_H_wset, smul_comm, smul_add, smul_smul]
  obtain ⟨h0, h1⟩ := DirtyToffoli.sf_measure_reset_leaves (qs := qs) t y z
    (z * (if RegEncoding.bit t y then (-1 : ℂ) else 1))
  simp only [evalChX, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, hH, h0, h1]
  have e : DirtyToffoli.wset t false y = RegEncoding.writeNat (qubitReg t) 0 y := by
    simp [DirtyToffoli.wset]
  rw [e]
  cases hb : RegEncoding.bit t y <;> simp [smul_smul]
-- END sf_leaf_measure

/-- (c) The `CZ` ket law and `condOnLast (czGate a b)` on a leaf: sign `-1` exactly on the
outcome-`1` leaves with both control bits set. -/
-- BEGIN sf_leaf_cz
theorem sf_cz_eval_eq (a b : ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (czGate a b) ψ = LowerGateClass.evalL (DirtyToffoli.czGate a b) ψ := by
  simp [czGate, DirtyToffoli.czGate, DirtyToffoli.gseq, LowerGateClass.evalL_seq,
    LowerGateClass.evalL_id]

theorem sf_leaf_cz (a b : ℕ) (hab : a ≠ b) (l : Leaf qs) (z : ℂ) (y : qs.Basis)
    (hl : l.st = z • qs.ket y) :
    evalChX (condOnLast (czGate a b)) [l] =
      [{ l with st := (if l.rcd.getLastD false && (RegEncoding.bit a y && RegEncoding.bit b y)
          then -z else z) • qs.ket y }] := by
  rw [evalChX_condOnLast]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [sf_cz_eval_eq, hl, LowerGateClass.evalL_smul, DirtyToffoli.sf_czGate_ket hab, smul_comm]
  cases l.rcd.getLastD false <;> cases RegEncoding.bit a y <;> cases RegEncoding.bit b y <;>
    simp
-- END sf_leaf_cz

/-- (d) The measured AND uncompute: every leaf is halved in weight, the branch doubles, and the
state is the coherent `tof a b t` of the basis state (the sign cancels). -/
-- BEGIN sf_leafInv_andUncomputeX
theorem sf_leaf_and (a b t : ℕ) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (y : qs.Basis) (hy : RegEncoding.bit t y = (RegEncoding.bit a y && RegEncoding.bit b y))
    (l : Leaf qs) (z : ℂ) (hl : l.st = z • qs.ket y) :
    (evalChX (andUncomputeX a b t) [l]).length = 2 ∧
    ∀ m ∈ evalChX (andUncomputeX a b t) [l],
      m.st = (((1 : ℂ) / Real.sqrt (2 : ℝ)) * z) • qs.ket (runQ [QOp.tof a b t] y) := by
  have e : evalChX (andUncomputeX a b t) [l] =
      evalChX (condOnLast (czGate a b))
        (evalChX (.seq (.unitary (.H t)) (.measureReset t)) [l]) := rfl
  have hr : runQ [QOp.tof a b t] y = DirtyToffoli.wset t false y := by
    have := DirtyToffoli.toffoliBasis_eq_wset (qs := qs) hab hat hbt y
    simp only [runQ_cons, runQ_nil, QOp.applyQ]
    rw [this, ← hy, Bool.xor_self]
  have e0 : DirtyToffoli.wset t false y = RegEncoding.writeNat (qubitReg t) 0 y := by
    simp [DirtyToffoli.wset]
  have ha : RegEncoding.bit a (RegEncoding.writeNat (qubitReg t) 0 y) = RegEncoding.bit a y := by
    rw [← e0]; exact DirtyToffoli.bit_wset_ne hat _ _
  have hb : RegEncoding.bit b (RegEncoding.writeNat (qubitReg t) 0 y) = RegEncoding.bit b y := by
    rw [← e0]; exact DirtyToffoli.bit_wset_ne hbt _ _
  rw [e, sf_leaf_measure t l z y hl, sf_evalChX_singleton]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [sf_leaf_cz a b hab _ _ _ rfl, sf_leaf_cz a b hab _ _ _ rfl, hr, e0, ha, hb, ← hy]
  refine ⟨rfl, ?_⟩
  intro m hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at hm
  rcases hm with rfl | rfl
  · simp
  · cases RegEncoding.bit t y <;> simp

theorem sf_leafInv_andUncomputeX (a b t : ℕ) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (y : qs.Basis) (hy : RegEncoding.bit t y = (RegEncoding.bit a y && RegEncoding.bit b y))
    (n : ℕ) (z : ℂ) (L : Branch qs) (hL : sf_LeafInv qs n z y L) :
    sf_LeafInv qs (2 * n) (((1 : ℂ) / Real.sqrt (2 : ℝ)) * z)
      (runQ [QOp.tof a b t] y) (evalChX (andUncomputeX a b t) L) := by
  obtain ⟨hn, hst⟩ := hL
  subst hn
  rw [sf_evalChX_singleton]
  refine ⟨?_, ?_⟩
  · induction L with
    | nil => simp
    | cons l L ih =>
      rw [List.flatMap_cons, List.length_append, (sf_leaf_and a b t hab hat hbt y hy l z
        (hst l (by simp))).1, ih (fun l' hl' => hst l' (by simp [hl']))]
      simp only [List.length_cons]; ring
  · intro m hm
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.1 hm
    exact (sf_leaf_and a b t hab hat hbt y hy l z (hst l hl)).2 m hm
-- END sf_leafInv_andUncomputeX

/-- (a') the leaf invariant is preserved by a `toLow` block. -/
-- BEGIN sf_leafInv_unitary
theorem sf_leafInv_unitary (ops : List QOp) (y : qs.Basis) (n : ℕ) (z : ℂ) (L : Branch qs)
    (hL : sf_LeafInv qs n z y L) :
    sf_LeafInv qs n z (runQ ops y) (evalChX (.unitary (toLow ops)) L) := by
  obtain ⟨hn, hst⟩ := hL
  refine ⟨by simp [evalChX, hn], ?_⟩
  intro m hm
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  simp [hst l hl, LowerGateClass.evalL_smul, evalL_toLow_ket]
-- END sf_leafInv_unitary

/-! ## N11  C3 -/

/-- The classical stage state of a basis ket (through `bits`). -/
-- BEGIN sf_gid_head_runQ
theorem sf_gid_head_runQ (k : ℕ) (A B C : ℕ → ℕ) (b : qs.Basis) (hL : Layout (k + 2) A B C)
    (hc : ∀ i < k + 1, RegEncoding.bit (C (i + 1)) b = false) :
    sf_gidSt A B C k k (fun i => bits b (A i)) (fun i => bits b (B i)) (bits b)
      (bits (runQ (gidHead k A B C) b)) := by
  rw [bits_runQ]
  exact sf_gid_head k A B C (bits b) hL hc
-- END sf_gid_head_runQ

/-- One backward round of the measured form on a leaf family at the stage state `j + 1`. -/
-- BEGIN sf_gidBwdRoundX_leaves
theorem sf_gidBwdRoundX_leaves (k : ℕ) (A B C : ℕ → ℕ) (hL : Layout (k + 2) A B C)
    (b0 : qs.Basis) (j : ℕ) (hj : j + 1 ≤ k) (y : qs.Basis)
    (hy : sf_gidSt A B C k (j + 1) (fun i => bits b0 (A i)) (fun i => bits b0 (B i))
      (bits b0) (bits y))
    (n : ℕ) (z : ℂ) (L : Branch qs) (hL' : sf_LeafInv qs n z y L) :
    sf_LeafInv qs (2 * n) (((1 : ℂ) / Real.sqrt (2 : ℝ)) * z)
      (runQ (gidBwd A B C j) y) (evalChX (gidBwdRoundX A B C j) L) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  generalize (fun i => bits b0 (A i)) = α at hy
  generalize (fun i => bits b0 (B i)) = β at hy
  obtain ⟨hA0, hB0, hAB, hC, hR, hZ, hF⟩ := hy
  have fA := (hAB j (by omega)).1
  have fB := (hAB j (by omega)).2
  have fC1 := hC j (by omega)
  have fC2 : bits y (C (j + 2)) = sf_maj (α (j + 1)) (β (j + 1)) (sf_cy α β (j + 1)) := by
    rw [← sf_cy_succ]; exact hC (j + 1) le_rfl
  have hne1 : C (j + 1) ≠ C (j + 2) := by wne
  have hbits1 : bits (runQ [QOp.cnot (C (j + 1)) (C (j + 2))] y) =
      Function.update (bits y) (C (j + 2)) (xor (bits y (C (j + 2))) (bits y (C (j + 1)))) := by
    rw [bits_runQ, sf_run_cons, sf_run_nil, sf_apply_cnot_of_ne _ _ hne1]
  have h1 := sf_leafInv_unitary [QOp.cnot (C (j + 1)) (C (j + 2))] y n z L hL'
  have hy1 : RegEncoding.bit (C (j + 2)) (runQ [QOp.cnot (C (j + 1)) (C (j + 2))] y) =
      (RegEncoding.bit (A (j + 1)) (runQ [QOp.cnot (C (j + 1)) (C (j + 2))] y) &&
        RegEncoding.bit (B (j + 1)) (runQ [QOp.cnot (C (j + 1)) (C (j + 2))] y)) := by
    show bits _ (C (j + 2)) = (bits _ (A (j + 1)) && bits _ (B (j + 1)))
    rw [hbits1, Function.update_self, Function.update_of_ne (by wne),
      Function.update_of_ne (by wne), fA, fB, fC1, fC2]
    generalize α (j + 1) = x
    generalize β (j + 1) = y
    generalize sf_cy α β (j + 1) = z
    cases x <;> cases y <;> cases z <;> rfl
  have h2 := sf_leafInv_andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2)) (by wne) (by wne)
    (by wne) _ hy1 n z _ h1
  have h3 := sf_leafInv_unitary [QOp.cnot (C (j + 1)) (B (j + 1)),
    QOp.cnot (A (j + 1)) (B (j + 1)), QOp.cnot (C (j + 1)) (A (j + 1))] _ _ _ _ h2
  have e : runQ [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
      QOp.cnot (C (j + 1)) (A (j + 1))] (runQ [QOp.tof (A (j + 1)) (B (j + 1)) (C (j + 2))]
        (runQ [QOp.cnot (C (j + 1)) (C (j + 2))] y)) = runQ (gidBwd A B C j) y := rfl
  rw [e] at h3
  have e2 : evalChX (gidBwdRoundX A B C j) L = evalChX (.unitary (toLow
      [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
        QOp.cnot (C (j + 1)) (A (j + 1))])) (evalChX (andUncomputeX (A (j + 1)) (B (j + 1))
          (C (j + 2))) (evalChX (.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))])) L)) := rfl
  rw [e2]
  exact h3
-- END sf_gidBwdRoundX_leaves

/-- The measured tail from stage `j ≤ k`: `2 ^ (j + 1) · n` leaves, each `(1/√2)^(j+1) z •
|runQ (bwd part) y⟩`. -/
-- BEGIN sf_gidTail_leaves
theorem sf_gid_bwd_step (k : ℕ) (A B C : ℕ → ℕ) (b : ModelBasis) (α β : ℕ → Bool)
    (hL : Layout (k + 2) A B C) (r : ℕ) (hr : r + 1 ≤ k) (s : ModelBasis)
    (hs : sf_gidSt A B C k (r + 1) α β b s) :
    sf_gidSt A B C k r α β b (run (gidBwd A B C r) s) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  obtain ⟨hA0, hB0, hAB, hC, hR, hZ, hF⟩ := hs
  have fA := (hAB r (by omega)).1
  have fB := (hAB r (by omega)).2
  have fC1 := hC r (by omega)
  have fC2 : s (C (r + 2)) = sf_maj (α (r + 1)) (β (r + 1)) (sf_cy α β (r + 1)) := by
    rw [← sf_cy_succ]; exact hC (r + 1) le_rfl
  obtain ⟨tA, tB, tC, tO⟩ := sf_gid_round_bwd (A (r + 1)) (B (r + 1)) (C (r + 1)) (C (r + 2))
    (by wne) (by wne) (by wne) (by wne) (by wne) (by wne) s (run (gidBwd A B C r) s) rfl
    (α (r + 1)) (β (r + 1)) (sf_cy α β (r + 1)) fA fB fC1 fC2
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j hj1 hj2 => ?_, fun i hi1 hi2 => ?_,
    fun q hq1 hq2 => ?_⟩
  · rw [tO _ (by wne) (by wne) (by wne)]; exact hA0
  · rw [tO _ (by wne) (by wne) (by wne)]; exact hB0
  · rw [tO _ (by wne) (by wne) (by wne), tO _ (by wne) (by wne) (by wne)]
    exact hAB i (by omega)
  · rw [tO _ (by wne) (by wne) (by wne)]; exact hC i (by omega)
  · by_cases h : j = r + 1
    · subst h; exact ⟨tA, by rw [tB]; rfl⟩
    · rw [tO _ (by wne) (by wne) (by wne), tO _ (by wne) (by wne) (by wne)]
      exact hR j (by omega) hj2
  · by_cases h : i = r + 1
    · subst h; exact tC
    · rw [tO _ (by wne) (by wne) (by wne)]; exact hZ i (by omega) hi2
  · rw [tO q (hq1 (r + 1) (by omega)).1 (hq1 (r + 1) (by omega)).2 (hq2 (r + 1) (by omega))]
    exact hF q hq1 hq2

theorem sf_gidTail_leaves (k : ℕ) (A B C : ℕ → ℕ) (hL : Layout (k + 2) A B C)
    (b0 : qs.Basis) (j : ℕ) (hj : j ≤ k) (y : qs.Basis)
    (hy : sf_gidSt A B C k j (fun i => bits b0 (A i)) (fun i => bits b0 (B i))
      (bits b0) (bits y))
    (n : ℕ) (z : ℂ) (L : Branch qs) (hL' : sf_LeafInv qs n z y L) :
    sf_LeafInv qs (2 ^ (j + 1) * n) ((((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (j + 1)) * z)
      (runQ ((List.range j).reverse.flatMap (gidBwd A B C) ++
        [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) y)
      (evalChX (gidTailX A B C j) L) := by
  obtain ⟨nAA, nBB, nCC, nAB, nBA, nAC, nCA, nBC, nCB⟩ := sf_gid_nes k A B C hL
  have key : ∀ j, j ≤ k → ∀ (y : qs.Basis) (n : ℕ) (z : ℂ) (L : Branch qs),
      sf_gidSt A B C k j (fun i => bits b0 (A i)) (fun i => bits b0 (B i))
        (bits b0) (bits y) → sf_LeafInv qs n z y L →
      sf_LeafInv qs (2 ^ (j + 1) * n) ((((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (j + 1)) * z)
        (runQ ((List.range j).reverse.flatMap (gidBwd A B C) ++
          [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) y)
        (evalChX (gidTailX A B C j) L) := by
    intro j
    induction j with
    | zero =>
      intro hj y n z L hy hL'
      generalize (fun i => bits b0 (A i)) = α at hy
      generalize (fun i => bits b0 (B i)) = β at hy
      obtain ⟨hA0, hB0, hAB, hC, hR, hZ, hF⟩ := hy
      have hc1 : bits y (C 1) = (α 0 && β 0) := by
        have := hC 0 le_rfl
        simpa [sf_cy, sf_maj] using this
      have hy' : RegEncoding.bit (C 1) y =
          (RegEncoding.bit (A 0) y && RegEncoding.bit (B 0) y) := by
        show bits y (C 1) = (bits y (A 0) && bits y (B 0))
        rw [hc1, hA0, hB0]
      have h2 := sf_leafInv_andUncomputeX (A 0) (B 0) (C 1) (by wne) (by wne) (by wne) y hy'
        n z L hL'
      have h3 := sf_leafInv_unitary [QOp.cnot (A 0) (B 0)] _ _ _ _ h2
      have e : evalChX (gidTailX A B C 0) L = evalChX (.unitary (toLow [QOp.cnot (A 0) (B 0)]))
        (evalChX (andUncomputeX (A 0) (B 0) (C 1)) L) := rfl
      have e2 : runQ ((List.range 0).reverse.flatMap (gidBwd A B C) ++
          [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) y =
          runQ [QOp.cnot (A 0) (B 0)] (runQ [QOp.tof (A 0) (B 0) (C 1)] y) := rfl
      rw [e, e2]
      obtain ⟨hn, hst⟩ := h3
      refine ⟨by rw [hn]; ring, fun m hm => ?_⟩
      rw [hst m hm, pow_one]
    | succ j ih =>
      intro hj y n z L hy hL'
      have hj' : j + 1 ≤ k := hj
      have r1 := sf_gidBwdRoundX_leaves k A B C hL b0 j hj' y hy n z L hL'
      have hy2 : sf_gidSt A B C k j (fun i => bits b0 (A i)) (fun i => bits b0 (B i))
          (bits b0) (bits (runQ (gidBwd A B C j) y)) := by
        rw [bits_runQ]
        exact sf_gid_bwd_step k A B C (bits b0) _ _ hL j hj' _ hy
      have r2 := ih (by omega) _ _ _ _ hy2 r1
      have e : evalChX (gidTailX A B C (j + 1)) L =
          evalChX (gidTailX A B C j) (evalChX (gidBwdRoundX A B C j) L) := rfl
      rw [e]
      obtain ⟨hn, hst⟩ := r2
      refine ⟨by rw [hn]; ring, fun m hm => ?_⟩
      rw [hst m hm]
      have e2 : runQ ((List.range (j + 1)).reverse.flatMap (gidBwd A B C) ++
          [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) y =
          runQ ((List.range j).reverse.flatMap (gidBwd A B C) ++
            [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) (runQ (gidBwd A B C j) y) := by
        rw [← runQ_append]
        congr 1
        rw [List.range_succ, List.reverse_append]
        simp
      rw [e2]
      have e3 : (((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (j + 1)) * (((1 : ℂ) / Real.sqrt (2 : ℝ)) * z)
          = (((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (j + 1 + 1)) * z := by ring
      rw [e3]
  exact key j hj y n z L hy hL'
-- END sf_gidTail_leaves

/-- The measured adder on the ground ket, leaf form. -/
-- BEGIN sf_gidneyAddX_leaves
theorem sf_gidneyAddX_leaves (w : ℕ) (A B C : ℕ → ℕ) (b : qs.Basis) (hw : 2 ≤ w)
    (hL : Layout w A B C) (hc : ∀ i < w - 1, RegEncoding.bit (C (i + 1)) b = false) :
    sf_LeafInv qs (2 ^ (w - 1)) (((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (w - 1))
      (runQ (gidneyAdd w A B C) b) (evalChX (gidneyAddX w A B C) [⟨1, [], qs.ket b⟩]) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  have hc' : ∀ i < k + 1, RegEncoding.bit (C (i + 1)) b = false := fun i hi => hc i (by omega)
  have hy := sf_gid_head_runQ k A B C b hL hc'
  have h0 : sf_LeafInv qs 1 1 b [⟨1, [], qs.ket b⟩] :=
    ⟨rfl, fun l hl => by simp at hl; subst hl; simp⟩
  have h1 := sf_leafInv_unitary (gidHead k A B C) b 1 1 _ h0
  have h2 := sf_gidTail_leaves k A B C hL b k le_rfl _ hy 1 1 _ h1
  have e : evalChX (gidneyAddX (k + 2) A B C) [⟨1, [], qs.ket b⟩] =
      evalChX (gidTailX A B C k)
        (evalChX (.unitary (toLow (gidHead k A B C))) [⟨1, [], qs.ket b⟩]) := rfl
  rw [e]
  obtain ⟨hn, hst⟩ := h2
  have e2 : runQ (gidneyAdd (k + 2) A B C) b =
      runQ ((List.range k).reverse.flatMap (gidBwd A B C) ++
        [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]) (runQ (gidHead k A B C) b) := by
    show runQ (gidBig k A B C) b = _
    unfold gidBig
    rw [List.append_assoc, runQ_append]
  refine ⟨by rw [hn]; simp, fun m hm => ?_⟩
  rw [hst m hm, e2]
  simp
-- END sf_gidneyAddX_leaves

end Measured

-- BEGIN gidney_measured
theorem gidney_measured : gidneyMeasuredStmt := by
  intro qs _ _ _ w A B C b hw hL hc
  obtain ⟨hn, hst⟩ := sf_gidneyAddX_leaves w A B C b hw hL hc
  exact ⟨hn, hst⟩
-- END gidney_measured

/-! ## N12  C3n -/

section NeedsCorrection

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- The layout `A i = i`, `B i = 2 + i`, `C i = 3 + i` at width 2. -/
-- BEGIN sf_c3n_layout
theorem sf_c3n_layout : Layout 2 (fun i => i) (fun i => 2 + i) (fun i => 3 + i) := by
  unfold Layout
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try dsimp only at *) <;> omega
-- END sf_c3n_layout

/-- A basis state with `A 0`, `B 0` set and the carry `C 1` clear. -/
-- BEGIN sf_c3n_basis
theorem sf_c3n_basis : ∃ b : qs.Basis, RegEncoding.bit 0 b = true ∧ RegEncoding.bit 2 b = true ∧
    RegEncoding.bit 4 b = false := by
  refine ⟨ForShor.Lowering.Construct.DirtyToffoli.wset 0 true
    (ForShor.Lowering.Construct.DirtyToffoli.wset 2 true RegEncoding.zero), ?_, ?_, ?_⟩
  · rw [ForShor.Lowering.Construct.DirtyToffoli.bit_wset_self]
  · rw [ForShor.Lowering.Construct.DirtyToffoli.bit_wset_ne (by norm_num),
      ForShor.Lowering.Construct.DirtyToffoli.bit_wset_self]
  · rw [ForShor.Lowering.Construct.DirtyToffoli.bit_wset_ne (by norm_num),
      ForShor.Lowering.Construct.DirtyToffoli.bit_wset_ne (by norm_num), RegEncoding.bit_zero]
-- END sf_c3n_basis

/-- The uncorrected circuit has a leaf with sign `-1` on the coherent state when both low bits
are set (outcome `1`). -/
-- BEGIN sf_c3n_leaf
theorem sf_c3n_leaf (A B C : ℕ → ℕ) (b : qs.Basis) (hL : Layout 2 A B C)
    (h0 : RegEncoding.bit (A 0) b = true) (h1 : RegEncoding.bit (B 0) b = true)
    (hc : RegEncoding.bit (C 1) b = false) :
    ∃ l ∈ evalChX
        (.seq (.unitary (toLow (gidHead 0 A B C)))
          (.seq (.unitary (.H (C 1))) (.seq (.measureReset (C 1))
            (.unitary (toLow [QOp.cnot (A 0) (B 0)]))))) [⟨1, [], qs.ket b⟩],
      l.st = (-((1 : ℂ) / Real.sqrt (2 : ℝ))) • qs.ket (runQ (gidneyAdd 2 A B C) b) := by
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := hL
  have a0b0 : A 0 ≠ B 0 := hAB 0 (by norm_num) 0 (by norm_num)
  have a0c1 : A 0 ≠ C 1 := hAC 0 (by norm_num) 0 (by norm_num)
  have b0c1 : B 0 ≠ C 1 := hBC 0 (by norm_num) 0 (by norm_num)
  have a0b1 : A 0 ≠ B 1 := hAB 0 (by norm_num) 1 (by norm_num)
  have b0b1 : B 0 ≠ B 1 := fun h => by have := hB 0 (by norm_num) 1 (by norm_num) h; omega
  have a1b1 : A 1 ≠ B 1 := hAB 1 (by norm_num) 1 (by norm_num)
  have a1c1 : A 1 ≠ C 1 := hAC 1 (by norm_num) 0 (by norm_num)
  have b1c1 : B 1 ≠ C 1 := hBC 1 (by norm_num) 0 (by norm_num)
  have hcn : ∀ (c t p : ℕ) (y : qs.Basis), c ≠ t → p ≠ t →
      RegEncoding.bit p (cnotBasis c t y) = RegEncoding.bit p y := by
    intro c t p y hct hp
    rw [DirtyToffoli.cnotBasis_eq_wset hct, DirtyToffoli.bit_wset_ne hp]
  have ht1 : toffoliBasis (A 0) (B 0) (C 1) b = DirtyToffoli.wset (C 1) true b := by
    rw [DirtyToffoli.toffoliBasis_eq_wset a0b0 a0c1 b0c1, h0, h1, hc]; rfl
  set y1 := runQ (gidHead 0 A B C) b with hy1
  have hy1' : y1 = cnotBasis (A 1) (B 1) (cnotBasis (C 1) (B 1)
      (DirtyToffoli.wset (C 1) true b)) := by
    rw [hy1, ← ht1]; simp [gidHead, runQ, QOp.applyQ]
  have hbA : RegEncoding.bit (A 0) y1 = true := by
    rw [hy1', hcn _ _ _ _ a1b1 a0b1, hcn _ _ _ _ b1c1.symm a0b1,
      DirtyToffoli.bit_wset_ne a0c1, h0]
  have hbB : RegEncoding.bit (B 0) y1 = true := by
    rw [hy1', hcn _ _ _ _ a1b1 b0b1, hcn _ _ _ _ b1c1.symm b0b1,
      DirtyToffoli.bit_wset_ne b0c1, h1]
  have hbC : RegEncoding.bit (C 1) y1 = true := by
    rw [hy1', hcn _ _ _ _ a1b1 b1c1.symm, hcn _ _ _ _ b1c1.symm b1c1.symm,
      DirtyToffoli.bit_wset_self]
  have hadd : runQ (gidneyAdd 2 A B C) b = runQ [QOp.cnot (A 0) (B 0)]
      (DirtyToffoli.wset (C 1) false y1) := by
    have e : gidneyAdd 2 A B C = gidHead 0 A B C ++ [QOp.tof (A 0) (B 0) (C 1),
        QOp.cnot (A 0) (B 0)] := by simp [gidneyAdd, gidBig]
    rw [e, runQ_append, ← hy1, runQ_cons, runQ_cons, runQ_nil]
    simp only [QOp.applyQ, runQ, List.foldl]
    rw [DirtyToffoli.toffoliBasis_eq_wset a0b0 a0c1 b0c1, hbA, hbB, hbC]
    rfl
  have hH : LowerGateClass.evalL (LowGate.H (C 1)) (qs.ket y1) =
      ((1 / Real.sqrt (2 : ℝ) : ℂ)) • ((1 : ℂ) • qs.ket (DirtyToffoli.wset (C 1) false y1)
        + (-1 : ℂ) • qs.ket (DirtyToffoli.wset (C 1) true y1)) := by
    rw [DirtyToffoli.evalL_H_wset, hbC]; simp
  have hm := DirtyToffoli.sf_measure_reset_leaves (qs := qs) (C 1) y1 1 (-1)
  simp only [evalChX, List.map, evalL_toLow_ket, ← hy1, hH, hm.1, hm.2, List.flatMap,
    List.append_nil, List.nil_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil]
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), ?_⟩
  show LowerGateClass.evalL (toLow [QOp.cnot (A 0) (B 0)]) _ = _
  rw [hadd, LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, evalL_toLow_ket]
  simp only [one_smul, smul_neg, neg_smul]
-- END sf_c3n_leaf

end NeedsCorrection

-- BEGIN gidney_measured_needs_correction
theorem gidney_measured_needs_correction : gidneyMeasuredNeedsCorrectionStmt := by
  intro qs _ _ _
  obtain ⟨b, h0, h1, hc⟩ := sf_c3n_basis (qs := qs)
  refine ⟨fun i => i, fun i => 2 + i, fun i => 3 + i, b, sf_c3n_layout, hc, ?_⟩
  obtain ⟨l, hl, hst⟩ := sf_c3n_leaf (qs := qs) (fun i => i) (fun i => 2 + i) (fun i => 3 + i)
    b sf_c3n_layout h0 h1 hc
  refine ⟨l, hl, ?_⟩
  rw [hst]
  intro h
  have hk := Shor.QSemantics.ket_ne_zero qs (runQ (gidneyAdd 2 (fun i => i) (fun i => 2 + i)
    (fun i => 3 + i)) b)
  have hs : ((1 : ℂ) / (Real.sqrt (2 : ℝ) : ℂ)) ≠ 0 := by
    have : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    simp
  have h4 : ((2 : ℂ) * ((1 : ℂ) / (Real.sqrt (2 : ℝ) : ℂ))) •
      qs.ket (runQ (gidneyAdd 2 (fun i => i) (fun i => 2 + i) (fun i => 3 + i)) b) = 0 := by
    rw [neg_smul, neg_eq_iff_add_eq_zero] at h
    rw [mul_smul, two_smul]
    exact h
  rcases smul_eq_zero.1 h4 with h | h
  · exact mul_ne_zero two_ne_zero hs h
  · exact hk h
-- END gidney_measured_needs_correction

/-! ## N13  C4 and C4b -/

/-- `writeList` on a concatenation. -/
-- BEGIN sf_writeList_append
theorem sf_writeList_append (l1 l2 : List ℕ) (v : ℕ) (s : ModelBasis) :
    writeList (l1 ++ l2) v s = writeList l1 v (writeList l2 (v / 2 ^ l1.length) s) := by
  induction l1 generalizing v with
  | nil => simp [writeList]
  | cons q l1 ih =>
    simp only [List.cons_append, writeList, List.length_cons]
    rw [ih, Nat.div_div_eq_div_mul, ← pow_succ']
-- END sf_writeList_append

/-- `toNatList` on a concatenation. -/
-- BEGIN sf_toNatList_append
theorem sf_toNatList_append (l1 l2 : List ℕ) (s : ModelBasis) :
    toNatList (l1 ++ l2) s = toNatList l1 s + 2 ^ l1.length * toNatList l2 s := by
  induction l1 with
  | nil => simp
  | cons q l1 ih =>
    simp only [List.cons_append, toNatList_cons, ih, List.length_cons]
    cases s q <;> simp [Nat.bit] <;> ring
-- END sf_toNatList_append

/-- The `cuccaroAdd` list only reads `A i`, `B i` for `i < w`. -/
-- BEGIN sf_cuccaroAdd_congr
theorem sf_cuccaroAdd_congr (w : ℕ) (A A' B B' : ℕ → ℕ) (x : ℕ)
    (hA : ∀ i < w, A i = A' i) (hB : ∀ i < w, B i = B' i) :
    cuccaroAdd w A B x = cuccaroAdd w A' B' x := by
  match w, hA, hB with
  | 0, _, _ => rfl
  | 1, hA, hB => simp [cuccaroAdd, hA 0 (by omega), hB 0 (by omega)]
  | 2, hA, hB =>
    simp [cuccaroAdd, cuc2, hA 0 (by omega), hB 0 (by omega), hA 1 (by omega), hB 1 (by omega)]
  | 3, hA, hB =>
    simp [cuccaroAdd, cuc3, hA 0 (by omega), hB 0 (by omega), hA 1 (by omega), hB 1 (by omega),
      hA 2 (by omega), hB 2 (by omega)]
  | k + 4, hA, hB =>
    have m1 : (List.range (k + 2)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 1))) =
        (List.range (k + 2)).map (fun i => QOp.cnot (A' (i + 1)) (B' (i + 1))) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hA (i + 1) (by omega), hB (i + 1) (by omega)]
    have m2 : (List.range (k + 1)).map (fun i => QOp.cnot (A (i + 2)) (A (i + 1))) =
        (List.range (k + 1)).map (fun i => QOp.cnot (A' (i + 2)) (A' (i + 1))) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hA (i + 2) (by omega), hA (i + 1) (by omega)]
    have m3 : (List.range k).map (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2))) =
        (List.range k).map (fun i => QOp.tof (A' (i + 1)) (B' (i + 2)) (A' (i + 2))) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hA (i + 1) (by omega), hB (i + 2) (by omega), hA (i + 2) (by omega)]
    have m4 : (List.range (k + 1)).map (fun i => QOp.x (B (i + 1))) =
        (List.range (k + 1)).map (fun i => QOp.x (B' (i + 1))) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hB (i + 1) (by omega)]
    have m5 : (List.range (k + 1)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 2))) =
        (List.range (k + 1)).map (fun i => QOp.cnot (A' (i + 1)) (B' (i + 2))) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hA (i + 1) (by omega), hB (i + 2) (by omega)]
    have m6 : (List.range (k + 3)).map (fun i => QOp.cnot (A i) (B i)) =
        (List.range (k + 3)).map (fun i => QOp.cnot (A' i) (B' i)) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [hA i (by omega), hB i (by omega)]
    simp only [cuccaroAdd, cucBig, m1, m2, m3, m4, m5, m6, hA 0 (by omega), hB 0 (by omega),
      hA 1 (by omega), hB 1 (by omega), hA (k + 1) (by omega), hB (k + 1) (by omega),
      hA (k + 2) (by omega), hB (k + 2) (by omega), hA (k + 3) (by omega),
      hB (k + 3) (by omega)]
-- END sf_cuccaroAdd_congr

/-- The shifted-out bits of `src` do not matter. -/
-- BEGIN sf_sliced_arith
theorem sf_sliced_arith (w shift S : ℕ) (h : shift ≤ w) :
    (2 ^ shift * S) % 2 ^ w = 2 ^ shift * (S % 2 ^ (w - shift)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_mod_mul_left]
-- END sf_sliced_arith

/-- Assembly (add): the low `shift` bits of `dst` stay, the surviving bits get the width-`e` sum. -/
-- BEGIN sf_sliced_add_assemble
theorem sf_sliced_arith4 (P M Dl X : ℕ) (hM : 0 < M) (hDl : Dl < P) :
    (Dl + P * X) % (P * M) = Dl + P * (X % M) := by
  have hr : X % M < M := Nat.mod_lt _ hM
  have hd := Nat.div_add_mod X M
  generalize X % M = r at *
  generalize X / M = q at *
  have e : Dl + P * X = (Dl + P * r) + (P * M) * q := by
    calc Dl + P * X = Dl + P * (M * q + r) := by rw [hd]
      _ = (Dl + P * r) + (P * M) * q := by ring
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at h1
  linarith

/-- Core of the slice assembly: only the surviving block is rewritten. -/
theorem sf_sliced_core (dst : List ℕ) (shift e : ℕ) (hn : dst.length = shift + e)
    (hnd : dst.Nodup) (X V : ℕ) (s : ModelBasis)
    (hV : toNatList (dst.take shift) s + 2 ^ shift * (X % 2 ^ e) = V % 2 ^ dst.length) :
    writeList (dst.drop shift) X s = writeList dst V s := by
  have hdl : (dst.take shift).length = shift := by simp; omega
  have hdh : (dst.drop shift).length = e := by simp; omega
  have hnd' : (dst.take shift ++ dst.drop shift).Nodup := by rw [List.take_append_drop]; exact hnd
  have hnd2 := List.nodup_append.1 hnd'
  have hApp : ∀ u, toNatList dst u =
      toNatList (dst.take shift) u + 2 ^ shift * toNatList (dst.drop shift) u := by
    intro u
    have := sf_toNatList_append (dst.take shift) (dst.drop shift) u
    rwa [List.take_append_drop, hdl] at this
  refine sf_writeList_unique dst hnd V s _ ?_ ?_
  · intro q hq
    exact sf_writeList_of_not_mem _ _ _ _ (fun h' => hq (List.mem_of_mem_drop h'))
  · rw [hApp, sf_toNatList_writeList_of_disjoint _ _ (fun q hq hq' => hnd2.2.2 q hq q hq' rfl),
      sf_toNatList_writeList _ hnd2.2.1, hdh]
    exact hV
theorem sf_sliced_add_assemble (src dst : List ℕ) (shift : ℕ) (s s' : ModelBasis)
    (hl : src.length = dst.length) (hsh : shift ≤ dst.length) (hnd : dst.Nodup)
    (h : s' = writeList (dst.drop shift)
      ((toNatList (dst.drop shift) s + toNatList (src.take (dst.length - shift)) s) %
        2 ^ (dst.length - shift)) s) :
    s' = writeList dst ((toNatList dst s + 2 ^ shift * toNatList src s) % 2 ^ dst.length) s := by
  obtain ⟨e, he⟩ : ∃ e, e = dst.length - shift := ⟨_, rfl⟩
  rw [← he] at h
  have hn : dst.length = shift + e := by omega
  have hst : (src.take e).length = e := by simp; omega
  have hdl : (dst.take shift).length = shift := by simp; omega
  subst h
  refine sf_sliced_core dst shift e hn hnd _ _ s ?_
  have hpow : 2 ^ dst.length = 2 ^ shift * 2 ^ e := by rw [hn, pow_add]
  have hD : toNatList dst s = toNatList (dst.take shift) s +
      2 ^ shift * toNatList (dst.drop shift) s := by
    have := sf_toNatList_append (dst.take shift) (dst.drop shift) s
    rwa [List.take_append_drop, hdl] at this
  have hS : toNatList src s = toNatList (src.take e) s + 2 ^ e * toNatList (src.drop e) s := by
    have := sf_toNatList_append (src.take e) (src.drop e) s
    rwa [List.take_append_drop, hst] at this
  have hDl : toNatList (dst.take shift) s < 2 ^ shift := by
    have := toNatList_lt (dst.take shift) s; rwa [hdl] at this
  have hM : 0 < 2 ^ e := by positivity
  have final : (toNatList (dst.take shift) s + 2 ^ shift * toNatList (dst.drop shift) s +
      2 ^ shift * (toNatList (src.take e) s + 2 ^ e * toNatList (src.drop e) s)) %
        (2 ^ shift * 2 ^ e) = toNatList (dst.take shift) s +
          2 ^ shift * ((toNatList (dst.drop shift) s + toNatList (src.take e) s) % 2 ^ e) := by
    rw [show toNatList (dst.take shift) s + 2 ^ shift * toNatList (dst.drop shift) s +
        2 ^ shift * (toNatList (src.take e) s + 2 ^ e * toNatList (src.drop e) s) =
        toNatList (dst.take shift) s + 2 ^ shift * ((toNatList (dst.drop shift) s +
          toNatList (src.take e) s) + 2 ^ e * toNatList (src.drop e) s) by ring,
      sf_sliced_arith4 _ _ _ _ hM hDl, Nat.add_mul_mod_self_left]
  rw [hD, hS, hpow]
  simp only [Nat.mod_mod]
  rw [final]
-- END sf_sliced_add_assemble

/-- Assembly (sub). -/
-- BEGIN sf_sliced_sub_assemble
theorem sf_sliced_sub_assemble (src dst : List ℕ) (shift : ℕ) (s s' : ModelBasis)
    (hl : src.length = dst.length) (hsh : shift ≤ dst.length) (hnd : dst.Nodup)
    (h : s' = writeList (dst.drop shift)
      ((toNatList (dst.drop shift) s +
        (2 ^ (dst.length - shift) -
          toNatList (src.take (dst.length - shift)) s % 2 ^ (dst.length - shift))) %
        2 ^ (dst.length - shift)) s) :
    s' = writeList dst ((toNatList dst s +
      (2 ^ dst.length - (2 ^ shift * toNatList src s) % 2 ^ dst.length)) % 2 ^ dst.length) s := by
  obtain ⟨e, he⟩ : ∃ e, e = dst.length - shift := ⟨_, rfl⟩
  rw [← he] at h
  have hn : dst.length = shift + e := by omega
  have hst : (src.take e).length = e := by simp; omega
  have hdl : (dst.take shift).length = shift := by simp; omega
  subst h
  refine sf_sliced_core dst shift e hn hnd _ _ s ?_
  have hpow : 2 ^ dst.length = 2 ^ shift * 2 ^ e := by rw [hn, pow_add]
  have hD : toNatList dst s = toNatList (dst.take shift) s +
      2 ^ shift * toNatList (dst.drop shift) s := by
    have := sf_toNatList_append (dst.take shift) (dst.drop shift) s
    rwa [List.take_append_drop, hdl] at this
  have hS : toNatList src s = toNatList (src.take e) s + 2 ^ e * toNatList (src.drop e) s := by
    have := sf_toNatList_append (src.take e) (src.drop e) s
    rwa [List.take_append_drop, hst] at this
  have hDl : toNatList (dst.take shift) s < 2 ^ shift := by
    have := toNatList_lt (dst.take shift) s; rwa [hdl] at this
  have hT : toNatList (src.take e) s < 2 ^ e := by
    have := toNatList_lt (src.take e) s; rwa [hst] at this
  have hM : 0 < 2 ^ e := by positivity
  have hSm : toNatList src s % 2 ^ e = toNatList (src.take e) s := by
    rw [hS, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hT
  have hP := sf_sliced_arith dst.length shift (toNatList src s) (by omega)
  rw [← he, hSm] at hP
  have hTm : toNatList (src.take e) s % 2 ^ e = toNatList (src.take e) s := Nat.mod_eq_of_lt hT
  have hsub : 2 ^ shift * 2 ^ e - 2 ^ shift * toNatList (src.take e) s =
      2 ^ shift * (2 ^ e - toNatList (src.take e) s) := by
    have h1 := Nat.mul_le_mul_left (2 ^ shift) hT.le
    zify [h1, hT.le]
    ring
  rw [hP, hD, hpow, hTm, hsub]
  simp only [Nat.mod_mod]
  rw [show toNatList (dst.take shift) s + 2 ^ shift * toNatList (dst.drop shift) s +
      2 ^ shift * (2 ^ e - toNatList (src.take e) s) = toNatList (dst.take shift) s +
      2 ^ shift * (toNatList (dst.drop shift) s + (2 ^ e - toNatList (src.take e) s)) by ring,
    sf_sliced_arith4 _ _ _ _ hM hDl]
-- END sf_sliced_sub_assemble

-- BEGIN sliced_add
theorem sliced_add : slicedAddStmt := by

  intro src dst x shift s hl h2 hn hx
  have hsh : shift ≤ dst.length := by omega
  have hst : (src.take (dst.length - shift)).length = dst.length - shift := by simp; omega
  have hdh : (dst.drop shift).length = dst.length - shift := by simp
  have hnd0 : dst.Nodup := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
  have hn' : (src.take (dst.length - shift) ++ dst.drop shift ++ [x]).Nodup :=
    List.Nodup.sublist (((List.take_sublist _ _).append (List.drop_sublist _ _)).append
      (List.Sublist.refl _)) hn
  have hA : ∀ i < dst.length - shift,
      src.getD i 0 = (src.take (dst.length - shift)).getD i 0 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  have hB : ∀ i < dst.length - shift, dst.getD (i + shift) 0 = (dst.drop shift).getD i 0 := by
    intro i _
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  have hc := cuccaro_add (src.take (dst.length - shift)) (dst.drop shift) x s
    (by rw [hst, hdh]) (by rw [hdh]; exact h2) hn' hx
  rw [hdh] at hc
  have e : slicedAdd dst.length shift false (fun i => src.getD i 0) (fun i => dst.getD i 0) x =
      cuccaroAdd (dst.length - shift) (fun i => src.getD i 0)
        (fun i => dst.getD (i + shift) 0) x := by
    first | rfl | simp [slicedAdd, shiftedAddWidth]
  rw [e, sf_cuccaroAdd_congr _ _ _ _ _ x hA hB]
  exact sf_sliced_add_assemble src dst shift s _ hl hsh hnd0 (by
    rw [hc, Nat.add_comm (toNatList (src.take (dst.length - shift)) s)
      (toNatList (dst.drop shift) s)])
-- END sliced_add

-- BEGIN sliced_sub
theorem sliced_sub : slicedSubStmt := by

  intro src dst x shift s hl h2 hn hx
  have hsh : shift ≤ dst.length := by omega
  have hst : (src.take (dst.length - shift)).length = dst.length - shift := by simp; omega
  have hdh : (dst.drop shift).length = dst.length - shift := by simp
  have hnd0 : dst.Nodup := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
  have hn' : (src.take (dst.length - shift) ++ dst.drop shift ++ [x]).Nodup :=
    List.Nodup.sublist (((List.take_sublist _ _).append (List.drop_sublist _ _)).append
      (List.Sublist.refl _)) hn
  have hA : ∀ i < dst.length - shift,
      src.getD i 0 = (src.take (dst.length - shift)).getD i 0 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  have hB : ∀ i < dst.length - shift, dst.getD (i + shift) 0 = (dst.drop shift).getD i 0 := by
    intro i _
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  have hc := cuccaro_sub (src.take (dst.length - shift)) (dst.drop shift) x s
    (by rw [hst, hdh]) (by rw [hdh]; exact h2) hn' hx
  rw [hdh] at hc
  have e : slicedAdd dst.length shift true (fun i => src.getD i 0) (fun i => dst.getD i 0) x =
      cuccaroSub (dst.length - shift) (fun i => src.getD i 0)
        (fun i => dst.getD (i + shift) 0) x := by
    first | rfl | simp [slicedAdd, shiftedAddWidth]
  rw [e]
  unfold cuccaroSub
  rw [sf_cuccaroAdd_congr _ _ _ _ _ x hA hB]
  exact sf_sliced_sub_assemble src dst shift s _ hl hsh hnd0 hc
-- END sliced_sub

end ForShor.Lowering.Construct.Adders
