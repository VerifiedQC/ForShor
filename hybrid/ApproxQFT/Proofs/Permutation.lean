import ApproxQFT.Proofs.Resources
import ApproxQFT.Model.Bridge
import Mathlib.Data.List.Induction

namespace ArithmeticAQFT
open Shor

/-- Three ordered primitive CNOTs, on the supplied physical addresses. -/
def swapCircuit (x y : ℕ) : LowGate :=
  .seq (.CNOT x y) (.seq (.CNOT y x) (.CNOT x y))

theorem eval_swapCircuit_ket (x y : ℕ) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (swapCircuit x y) (Model.qs.ket b) =
      Model.qs.ket (b ∘ Equiv.swap x y) := by
  simp only [swapCircuit, LowerGateClass.evalL_seq, LowerGateClass.evalL_CNOT_ket]
  apply congrArg Model.ket
  funext q
  by_cases h : x = y
  · subst y
    simp [Model.cnotBasis_eq]
  · have h' : y ≠ x := Ne.symm h
    by_cases hx : q = x <;> by_cases hy : q = y <;>
      cases bx : b x <;> cases by' : b y <;>
      simp_all [Model.cnotBasis_eq, Function.update, Equiv.swap_apply_def]

abbrev WireSwaps := List (ℕ × ℕ)

def WireSwaps.circuit (s : WireSwaps) : LowGate :=
  LowGate.sequence (s.map fun p => swapCircuit p.1 p.2)

def WireSwaps.run : WireSwaps → Model.ModelBasis → Model.ModelBasis
  | [], b => b
  | (x, y) :: rest, b => WireSwaps.run rest (b ∘ Equiv.swap x y)

theorem WireSwaps.eval_ket (s : WireSwaps) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) s.circuit (Model.qs.ket b) = Model.ket (s.run b) := by
  induction s generalizing b with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [circuit, List.map_cons, LowGate.sequence, LowerGateClass.evalL_seq,
      eval_swapCircuit_ket, run]
    exact ih _

theorem WireSwaps.run_append (s t : WireSwaps) (b : Model.ModelBasis) :
    (s ++ t).run b = t.run (s.run b) := by
  induction s generalizing b with
  | nil => rfl
  | cons p s ih => exact ih _

def reverseSwaps (xs : List ℕ) : WireSwaps :=
  List.bidirectionalRec (motive := fun _ => WireSwaps) [] (fun _ => [])
    (fun x _ y rest => (x,y) :: rest) xs

@[simp] theorem reverseSwaps_cons_append (x : ℕ) (xs : List ℕ) (y : ℕ) :
    reverseSwaps (x :: (xs ++ [y])) = (x,y) :: reverseSwaps xs :=
  List.bidirectionalRec_cons_append ..

private lemma swap_frame (b : Model.ModelBasis) {x y : ℕ} {xs : List ℕ}
    (hx : x ∉ xs) (hy : y ∉ xs) : xs.map (b ∘ Equiv.swap x y) = xs.map b := by
  apply List.map_congr_left
  intro q hq
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]

/-- A bank reversal changes exactly the order of the values on its listed wires. -/
theorem reverseSwaps_action (xs : List ℕ) (hd : xs.Nodup) (b : Model.ModelBasis) :
    xs.map ((reverseSwaps xs).run b) = (xs.map b).reverse ∧
    ∀ q ∉ xs, (reverseSwaps xs).run b q = b q := by
  induction xs using List.bidirectionalRec generalizing b with
  | nil => simp [reverseSwaps, WireSwaps.run]
  | singleton x => simp [reverseSwaps, WireSwaps.run]
  | cons_append x xs y ih =>
    have hx : x ∉ xs := by grind [List.nodup_cons, List.nodup_append]
    have hy : y ∉ xs := by grind [List.nodup_cons, List.nodup_append]
    have hd' := (List.nodup_append.mp (List.nodup_cons.mp hd).2).1
    obtain ⟨hm, hoff⟩ := ih hd' (b ∘ Equiv.swap x y)
    simp only [reverseSwaps_cons_append, WireSwaps.run]
    constructor
    · simp [List.map_append, hoff x hx, hoff y hy, hm, swap_frame b hx hy]
    · intro q hq
      have hq' : q ≠ x ∧ q ∉ xs ∧ q ≠ y := by simpa using hq
      rw [hoff q hq'.2.1, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hq'.1 hq'.2.2]

theorem reverseSwaps_length (xs : List ℕ) : (reverseSwaps xs).length = xs.length / 2 := by
  induction xs using List.bidirectionalRec with
  | nil => simp [reverseSwaps]
  | singleton x => simp [reverseSwaps]
  | cons_append x xs y ih =>
    simp only [reverseSwaps_cons_append, List.length_cons, List.length_append, List.length_nil]
    omega

/-- Exchange two equal-length lists pairwise. No contiguity is required. -/
theorem matchedSwaps_action (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hd : (xs ++ ys).Nodup) (b : Model.ModelBasis) :
    let out := WireSwaps.run (xs.zip ys) b
    xs.map out = ys.map b ∧ ys.map out = xs.map b ∧ ∀ q ∉ xs ++ ys, out q = b q := by
  induction xs generalizing ys b with
  | nil => cases ys <;> simp_all [WireSwaps.run]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hn : xs.length = ys.length := by simpa using hlen
      have hxx : x ∉ xs := by grind [List.nodup_cons, List.nodup_append]
      have hxy : x ∉ ys := by grind [List.nodup_cons, List.nodup_append]
      have hyx : y ∉ xs := by grind [List.nodup_cons, List.nodup_append]
      have hyy : y ∉ ys := by grind [List.nodup_cons, List.nodup_append]
      have hn' : (xs ++ ys).Nodup := by grind [List.nodup_cons, List.nodup_append]
      obtain ⟨hl, hr, hf⟩ := ih ys hn hn' (b ∘ Equiv.swap x y)
      dsimp only
      simp only [List.zip_cons_cons, WireSwaps.run, List.map_cons]
      rw [hf x (by simp [hxx,hxy]), hf y (by simp [hyx,hyy]), hl, hr,
        swap_frame b hxx hyx, swap_frame b hxy hyy]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        true_and]
      intro q hq
      have hq' : q ≠ x ∧ q ∉ xs ∧ q ≠ y ∧ q ∉ ys := by simpa [not_or, and_assoc] using hq
      rw [hf q (by simp [hq'.2.1,hq'.2.2.2]), Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hq'.1 hq'.2.2.1]

def blockSwaps (l t : List ℕ) : WireSwaps :=
  if l.length = t.length then l.zip t
  else reverseSwaps l ++ reverseSwaps t ++ reverseSwaps (l ++ t)

/-- Supply this emitter at balanced split nodes. -/
def balancedSwaps (r : Reg) : WireSwaps := blockSwaps (leftReg r).qubits (rightReg r).qubits

def balancedPermutation (r : Reg) : LowGate := (balancedSwaps r).circuit

theorem blockSwaps_action (l t : List ℕ) (hd : (l ++ t).Nodup) (b : Model.ModelBasis) :
    let out := (blockSwaps l t).run b
    (l ++ t).map out = (t ++ l).map b ∧ ∀ q ∉ l ++ t, out q = b q := by
  unfold blockSwaps
  split
  · rename_i h
    obtain ⟨hl, ht, hf⟩ := matchedSwaps_action l t h hd b
    exact ⟨by simp [ht,hl], hf⟩
  · let b₁ := (reverseSwaps l).run b
    let b₂ := (reverseSwaps t).run b₁
    have ⟨hld, htd, hdj⟩ := List.nodup_append'.mp hd
    obtain ⟨hl, fl⟩ := reverseSwaps_action l hld b
    obtain ⟨ht, ft⟩ := reverseSwaps_action t htd b₁
    obtain ⟨ha, fa⟩ := reverseSwaps_action (l ++ t) hd b₂
    have lt' : l.map b₂ = l.map b₁ := List.map_congr_left fun q hq =>
      ft q (fun h => hdj hq h)
    have tl' : t.map b₁ = t.map b := List.map_congr_left fun q hq =>
      fl q (fun h => hdj h hq)
    simp only [WireSwaps.run_append]
    constructor
    · rw [ha, List.map_append, lt', ht, tl', hl]
      simp
    · intro q hq
      exact (fa q hq).trans ((ft q (by grind)).trans (fl q (by grind)))

private lemma bits_value (xs : List ℕ) (b : Model.ModelBasis) :
    Model.toNatList xs b = (xs.map b).foldr Nat.bit 0 := by
  induction xs <;> simp [*]

theorem balancedSwaps_basis (r : Reg) (b : Model.ModelBasis) :
    (balancedSwaps r).run b = radixReverseBasis r (regSize r / 2) b := by
  let l := (leftReg r).qubits
  let t := (rightReg r).qubits
  have hcat : l ++ t = r.qubits := List.take_append_drop _ _
  obtain ⟨hmap,hout⟩ := blockSwaps_action l t (hcat ▸ r.nodup) b
  have hv : Model.mToNat r ((balancedSwaps r).run b) =
      2^(regSize r - regSize r / 2) * Model.mToNat (leftReg r) b + Model.mToNat (rightReg r) b := by
    change Model.toNatList r.qubits ((blockSwaps l t).run b) = _
    rw [← hcat, bits_value, hmap, ← bits_value, Model.toNatList_append]
    have ht : t.length = regSize r - regSize r / 2 := regSize_rightReg r
    rw [ht, Nat.add_comm]
    rfl
  rw [Model.radixReverseBasis_of_le (Nat.div_le_self _ _) b]
  change _ = Model.mWriteNat r (2^(regSize r - regSize r / 2) * Model.mToNat (leftReg r) b +
    Model.mToNat (rightReg r) b) b
  rw [← hv]
  apply Model.eq_of_agree_off (r := r)
  · intro q hq
    rw [Model.mWriteNat_agree_off _ _ _ _ hq]
    exact hout q (hcat ▸ hq)
  · exact (Model.mToNat_mWriteNat b (Model.mToNat_lt r ((balancedSwaps r).run b))).symm

theorem eval_balancedPermutation (r : Reg) (ψ : Model.State) :
    evalLowCLM (balancedPermutation r) ψ =
      evalLowCLM (.RadixReverse r (regSize r / 2)) ψ := by
  apply LinearMap.congr_fun (f := (evalLowCLM (balancedPermutation r)).toLinearMap)
    (g := (evalLowCLM (.RadixReverse r (regSize r / 2))).toLinearMap) _ ψ
  apply Model.lift_ext
  intro b
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) =
    LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b)
  rw [balancedPermutation, WireSwaps.eval_ket, LowerGateClass.evalL_radixReverse_ket_total,
    balancedSwaps_basis]
  rfl

end ArithmeticAQFT
