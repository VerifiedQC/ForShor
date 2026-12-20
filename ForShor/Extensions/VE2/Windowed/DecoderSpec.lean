import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.OrderFindingAnalysis
import ForShor.Extensions.W1.F0

/-!
# W05 / W11 · Computable Operational Continued-Fraction Order Decoder (`DecoderSpec`)

Defines a 100% computable continued-fraction order decoder `execCFDecode` using
Euclidean division (`euclidConvs`) and binary modular exponentiation (`modPow`),
with a constructive logarithmic termination bound `cfBound Q = 2 * Nat.log2 Q + 3`
(eliminating `Classical.choose` in `W1.RunNV.exists_cf`).

Main results (all sorry-free, zero `native_decide`, zero custom axioms):
* `modPow_eq`: `modPow a d N = (a ^ d) % N` unconditionally for all `a, d, N : ℕ`.
* `cfBound_complete`: constructive `ContinuedFractionSearchComplete cfBound`.
* `execCFDecode_eq_OF_post`: exact pointwise equality between computable `execCFDecode`
  and ForShor's `OF_post` for every `o < Q` and every complete search bound `T`.
* `execCFDecode_dvd_of_pos` & `execCFDecode_eq_ord_of_good`: exact-order soundness
  (only exact `ord` is credited by `execHitWeight`; zero and proper multiples receive 0).
-/

open Shor Shor.W1.F0

namespace Shor.VE2.Native.Decoder

/-! ## 1. Computable binary modular exponentiation -/

/-- Executable binary modular exponentiation (`O(log d)` multiplications). -/
def modPow (a d N : ℕ) : ℕ :=
  if hd : d = 0 then 1 % N
  else
    have : d / 2 < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) (by decide)
    let half := modPow a (d / 2) N
    let sq := (half * half) % N
    if d % 2 = 0 then sq else (sq * a) % N
termination_by d

theorem modPow_eq (a d N : ℕ) : modPow a d N = (a ^ d) % N := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    unfold modPow
    split_ifs with hd heven
    · subst hd; simp
    · have hlt : d / 2 < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) (by decide)
      change (modPow a (d / 2) N * modPow a (d / 2) N) % N = a ^ d % N
      rw [ih (d / 2) hlt, ← Nat.mul_mod, ← pow_add, show d / 2 + d / 2 = d by omega]
    · have hlt : d / 2 < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) (by decide)
      change (((modPow a (d / 2) N * modPow a (d / 2) N) % N) * a) % N = a ^ d % N
      rw [ih (d / 2) hlt, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ,
        show d / 2 + d / 2 + 1 = d by omega]

/-! ## 2. Computable rational convergents & Euclidean continued fractions -/

/-- Computable rational mirror of `Real.convergent`. -/
def ratConvergent : ℚ → ℕ → ℚ
  | q, 0 => ⌊q⌋
  | q, n + 1 => ⌊q⌋ + (ratConvergent (Int.fract q)⁻¹ n)⁻¹

private theorem ratConvergent_zero_arg (n : ℕ) : ratConvergent 0 n = 0 := by
  induction n with
  | zero => simp [ratConvergent]
  | succ n ih => simp [ratConvergent, ih]

private theorem real_fract_ratCast (q : ℚ) :
    Int.fract (q : ℝ) = ((Int.fract q : ℚ) : ℝ) := by
  rw [Int.fract, Int.fract, Rat.floor_cast, Rat.cast_sub, Rat.cast_intCast]

theorem real_convergent_eq_ratConvergent (q : ℚ) (n : ℕ) :
    Real.convergent (q : ℝ) n = ratConvergent q n := by
  induction n generalizing q with
  | zero =>
    simp [Real.convergent_zero, ratConvergent, Rat.floor_cast]
  | succ n ih =>
    simp only [Real.convergent_succ, ratConvergent, Rat.floor_cast]
    rw [real_fract_ratCast, ← Rat.cast_inv, ih (Int.fract q)⁻¹]

/-- Computable Euclidean list of all distinct continued-fraction convergents of `a / b`. -/
def euclidConvs (a b : ℕ) : List ℚ :=
  if hb : b = 0 then []
  else
    let q := a / b
    let r := a % b
    if hr : r = 0 then [(q : ℚ)]
    else
      have : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      (q : ℚ) :: (euclidConvs b r).map (fun c => (q : ℚ) + c⁻¹)
termination_by b

private theorem euclidConvs_of_mod_eq_zero {a b : ℕ} (hb : 0 < b) (hr : a % b = 0) :
    euclidConvs a b = [((a / b : ℕ) : ℚ)] := by
  conv_lhs => unfold euclidConvs
  rw [dif_neg hb.ne', dif_pos hr] <;> rfl

private theorem euclidConvs_of_mod_ne_zero {a b : ℕ} (hb : 0 < b) (hr : a % b ≠ 0) :
    euclidConvs a b =
      ((a / b : ℕ) : ℚ) :: (euclidConvs b (a % b)).map (fun c => ((a / b : ℕ) : ℚ) + c⁻¹) := by
  conv_lhs => unfold euclidConvs
  rw [dif_neg hb.ne', dif_neg hr] <;> rfl

theorem euclidConvs_length_pos {a b : ℕ} (hb : 0 < b) : 0 < (euclidConvs a b).length := by
  by_cases hr : a % b = 0
  · rw [euclidConvs_of_mod_eq_zero hb hr]; simp
  · rw [euclidConvs_of_mod_ne_zero hb hr]; simp

private theorem two_mul_mod_lt {r b : ℕ} (hr0 : 0 < r) (hrb : r < b) : 2 * (b % r) < b := by
  by_cases h : 2 * r ≤ b
  · have hlt : b % r < r := Nat.mod_lt b hr0
    omega
  · have hdiv : b / r = 1 := by
      have h1 : 1 ≤ b / r := Nat.div_pos hrb.le hr0
      have h2 : b / r < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hrem := Nat.div_add_mod b r
    rw [hdiv, mul_one] at hrem
    omega

private theorem nat_log2_succ_le {x y : ℕ} (hx : 0 < x) (h : 2 * x ≤ y) :
    Nat.log2 x + 1 ≤ Nat.log2 y := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ']
  calc
    2 * 2 ^ Nat.log 2 x ≤ 2 * x := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hx.ne')
    _ ≤ y := h

/-- Logarithmic step bound: Euclidean CF terminates in at most `2 * log₂ b + 2` convergents. -/
theorem euclidConvs_length_le : ∀ {b : ℕ} (a : ℕ), 0 < b →
    (euclidConvs a b).length ≤ 2 * Nat.log2 b + 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb
    by_cases hr1 : a % b = 0
    · rw [euclidConvs_of_mod_eq_zero hb hr1]
      simp only [List.length_cons, List.length_nil]
      omega
    · have hr1_pos : 0 < a % b := Nat.pos_of_ne_zero hr1
      have hr1_lt : a % b < b := Nat.mod_lt a hb
      rw [euclidConvs_of_mod_ne_zero hb hr1]
      simp only [List.length_cons, List.length_map]
      by_cases hr2 : b % (a % b) = 0
      · rw [euclidConvs_of_mod_eq_zero hr1_pos hr2]
        simp only [List.length_cons, List.length_nil]
        omega
      · have hr2_pos : 0 < b % (a % b) := Nat.pos_of_ne_zero hr2
        have hhalf : 2 * (b % (a % b)) < b := two_mul_mod_lt hr1_pos hr1_lt
        have hr2_lt : b % (a % b) < b := by omega
        have hlog : Nat.log2 (b % (a % b)) + 1 ≤ Nat.log2 b :=
          nat_log2_succ_le hr2_pos hhalf.le
        have hrec := ih (b % (a % b)) hr2_lt (a % b) hr2_pos
        rw [euclidConvs_of_mod_ne_zero hr1_pos hr2]
        simp only [List.length_cons, List.length_map]
        omega

private theorem rat_fract_natCast_div {a b : ℕ} (hb : 0 < b) :
    Int.fract ((a : ℚ) / (b : ℚ)) = ((a % b : ℕ) : ℚ) / (b : ℚ) := by
  have hfl : ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := Rat.floor_natCast_div_natCast a b
  rw [Int.fract, hfl, Int.cast_natCast]
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  field_simp [hb0]
  have hq : (a : ℚ) = (b : ℚ) * ((a / b : ℕ) : ℚ) + ((a % b : ℕ) : ℚ) := by exact_mod_cast hdiv
  linarith

private theorem stream_step_eq (q : ℚ) (hq : Int.fract q ≠ 0) (n : ℕ) :
    GenContFract.IntFractPair.stream q (n + 1) =
      GenContFract.IntFractPair.stream (Int.fract q)⁻¹ n := by
  induction n with
  | zero =>
    simp [GenContFract.IntFractPair.stream, GenContFract.IntFractPair.of, hq]
  | succ n ih =>
    change (GenContFract.IntFractPair.stream q (n + 1)).bind _ =
      (GenContFract.IntFractPair.stream (Int.fract q)⁻¹ n).bind _
    rw [ih]

private theorem stream_eq_none_iff : ∀ {b : ℕ} (a : ℕ), 0 < b → ∀ n : ℕ,
    GenContFract.IntFractPair.stream ((a : ℚ) / (b : ℚ)) (n + 1) = none ↔
      (euclidConvs a b).length - 1 ≤ n := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb n
    have hfr := rat_fract_natCast_div (a := a) hb
    by_cases hr : a % b = 0
    · have hfr0 : Int.fract ((a : ℚ) / (b : ℚ)) = 0 := by rw [hfr, hr]; simp
      have h1 : GenContFract.IntFractPair.stream ((a : ℚ) / (b : ℚ)) 1 = none := by
        simp [GenContFract.IntFractPair.stream, GenContFract.IntFractPair.of, hfr0]
      have hall : ∀ m, GenContFract.IntFractPair.stream ((a : ℚ) / (b : ℚ)) (m + 1) = none := by
        intro m
        induction m with
        | zero => exact h1
        | succ m ihm => exact GenContFract.IntFractPair.stream_isSeq _ ihm
      have hlen : (euclidConvs a b).length = 1 := by
        unfold euclidConvs; rw [dif_neg hb.ne', dif_pos hr]; rfl
      simp [hall n, hlen]
    · have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
      have hr_lt : a % b < b := Nat.mod_lt a hb
      have hfr_ne : Int.fract ((a : ℚ) / (b : ℚ)) ≠ 0 := by
        rw [hfr]
        exact div_ne_zero (Nat.cast_ne_zero.mpr hr) (Nat.cast_ne_zero.mpr hb.ne')
      have hinv : (Int.fract ((a : ℚ) / (b : ℚ)))⁻¹ = (b : ℚ) / ((a % b : ℕ) : ℚ) := by
        rw [hfr, inv_div]
      have hlen : (euclidConvs a b).length = (euclidConvs b (a % b)).length + 1 := by
        conv_lhs => unfold euclidConvs
        rw [dif_neg hb.ne', dif_neg hr]
        simp
      have hpos_rec : 0 < (euclidConvs b (a % b)).length := euclidConvs_length_pos hr_pos
      cases n with
      | zero =>
        rw [stream_step_eq _ hfr_ne 0, hinv]
        simp only [GenContFract.IntFractPair.stream, reduceCtorEq, false_iff]
        omega
      | succ m =>
        rw [stream_step_eq _ hfr_ne (m + 1), hinv, ih (a % b) hr_lt b hr_pos m, hlen]
        omega

theorem gcf_terminatedAt_iff {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    (GenContFract.of ((a : ℝ) / (b : ℝ))).TerminatedAt n ↔
      (euclidConvs a b).length - 1 ≤ n := by
  have hcast : ((a : ℝ) / (b : ℝ)) = (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  have hs : (GenContFract.of ((a : ℝ) / (b : ℝ))).TerminatedAt n ↔
      (GenContFract.of ((a : ℚ) / (b : ℚ))).TerminatedAt n := by
    unfold GenContFract.TerminatedAt Stream'.Seq.TerminatedAt
    rw [← GenContFract.coe_of_s_get?_rat_eq hcast n, Option.map_eq_none_iff]
  rw [hs, GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
  exact stream_eq_none_iff a hb n

/-! ## 3. Constructive `O(log Q)` termination bound `cfBound` -/

/-- Constructive explicit step bound (`cfBound (2 ^ 4096) = 8195`). -/
def cfBound (Q : ℕ) : ℕ := 2 * Nat.log2 Q + 3

theorem cfBound_complete : ContinuedFractionSearchComplete cfBound := by
  intro Q o ho
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le o) ho
  have hpos := euclidConvs_length_pos (a := o) hQ
  have hle := euclidConvs_length_le o hQ
  refine ⟨(euclidConvs o Q).length - 1, ?_, (gcf_terminatedAt_iff hQ _).mpr le_rfl⟩
  unfold cfBound
  omega

/-! ## 4. Exact convergent-set equivalence & executable decoder `execCFDecode` -/

private theorem ratConvergent_mem_euclidConvs : ∀ {b : ℕ} (a : ℕ), 0 < b → ∀ t : ℕ,
    ratConvergent ((a : ℚ) / (b : ℚ)) t ∈ euclidConvs a b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb t
    have hfl : ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := Rat.floor_natCast_div_natCast a b
    have hfr := rat_fract_natCast_div (a := a) hb
    by_cases hr : a % b = 0
    · rw [euclidConvs_of_mod_eq_zero hb hr]
      have hfr0 : Int.fract ((a : ℚ) / (b : ℚ)) = 0 := by rw [hfr, hr]; simp
      cases t with
      | zero => simp only [ratConvergent, hfl, Int.cast_natCast, List.mem_singleton]
      | succ t =>
        simp only [ratConvergent, hfl, Int.cast_natCast, hfr0]
        simp [ratConvergent_zero_arg]
    · rw [euclidConvs_of_mod_ne_zero hb hr]
      have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
      have hr_lt : a % b < b := Nat.mod_lt a hb
      have hinv : (Int.fract ((a : ℚ) / (b : ℚ)))⁻¹ = (b : ℚ) / ((a % b : ℕ) : ℚ) := by
        rw [hfr, inv_div]
      cases t with
      | zero =>
        simp only [ratConvergent, hfl, Int.cast_natCast]
        exact List.mem_cons_self
      | succ t =>
        simp only [ratConvergent, hfl, hinv, Int.cast_natCast, List.mem_cons, List.mem_map]
        right
        exact ⟨ratConvergent ((b : ℚ) / ((a % b : ℕ) : ℚ)) t, ih (a % b) hr_lt b hr_pos t, rfl⟩

private theorem mem_euclidConvs_exists : ∀ {b : ℕ} (a : ℕ), 0 < b → ∀ c ∈ euclidConvs a b,
    ∃ t < (euclidConvs a b).length, ratConvergent ((a : ℚ) / (b : ℚ)) t = c := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb c hc
    have hfl : ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := Rat.floor_natCast_div_natCast a b
    have hfr := rat_fract_natCast_div (a := a) hb
    by_cases hr : a % b = 0
    · rw [euclidConvs_of_mod_eq_zero hb hr] at hc ⊢
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨0, by simp, by simp only [ratConvergent, hfl, Int.cast_natCast]⟩
    · rw [euclidConvs_of_mod_ne_zero hb hr] at hc ⊢
      have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
      have hr_lt : a % b < b := Nat.mod_lt a hb
      have hinv : (Int.fract ((a : ℚ) / (b : ℚ)))⁻¹ = (b : ℚ) / ((a % b : ℕ) : ℚ) := by
        rw [hfr, inv_div]
      rcases List.mem_cons.mp hc with rfl | htail
      · exact ⟨0, by simp, by simp only [ratConvergent, hfl, Int.cast_natCast]⟩
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp htail
        obtain ⟨t, ht, hconv⟩ := ih (a % b) hr_lt b hr_pos c' hc'
        refine ⟨t + 1, ?_, ?_⟩
        · simp only [List.length_cons, List.length_map]
          omega
        · simp only [ratConvergent, hfl, Int.cast_natCast, hinv, hconv]

/-- Minimum positive element of a list, or `0` if the list is empty. -/
def minPos (xs : List ℕ) : ℕ :=
  xs.foldr (fun d acc => if acc = 0 then d else min d acc) 0

private theorem minPos_eq_finset_min' (xs : List ℕ) (hpos : ∀ d ∈ xs, 0 < d) :
    minPos xs = if h : xs.toFinset.Nonempty then xs.toFinset.min' h else 0 := by
  induction xs with
  | nil => simp [minPos]
  | cons x xs ih =>
    have hx : 0 < x := hpos x List.mem_cons_self
    have hrest : ∀ d ∈ xs, 0 < d := fun d hd => hpos d (List.mem_cons_of_mem _ hd)
    have ih' := ih hrest
    have hne_cons : (x :: xs).toFinset.Nonempty := ⟨x, by simp⟩
    rw [dif_pos hne_cons]
    simp only [minPos, List.foldr_cons] at ih' ⊢
    by_cases hne : xs.toFinset.Nonempty
    · rw [dif_pos hne] at ih'
      have hm_pos : 0 < xs.toFinset.min' hne :=
        hrest _ (List.mem_toFinset.mp (Finset.min'_mem _ hne))
      rw [ih', if_neg hm_pos.ne']
      apply le_antisymm
      · apply Finset.le_min'
        intro y hy
        rw [List.toFinset_cons, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (Finset.min'_le _ _ hy)
      · apply le_min
        · exact Finset.min'_le _ _ (by simp)
        · exact Finset.min'_le _ _ (by
            rw [List.toFinset_cons, Finset.mem_insert]
            exact Or.inr (Finset.min'_mem _ hne))
    · rw [dif_neg hne] at ih'
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys => exact absurd ⟨y, by simp⟩ hne
      subst hnil
      simp [ih']

/-- **Executable continued-fraction order decoder.**
Computes all continued-fraction convergent denominators of `o / Q` via Euclidean
division, filters to positive divisors passing `a^d % N = 1` via `modPow`, and
returns the least passing denominator (or `0` if none). -/
def execCFDecode (a N o Q : ℕ) : ℕ :=
  minPos (((euclidConvs o Q).map (·.den)).filter (fun d => decide (0 < d ∧ modPow a d N = 1)))

theorem execCFDecode_eq_OF_post (inst : ShorOrderFindingInstance) {o Q : ℕ}
    (hQ : 0 < Q) (ho : o < Q) {T : ℕ → ℕ} (hT : ContinuedFractionSearchComplete T) :
    execCFDecode inst.a inst.N o Q =
      OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o Q := by
  let verify : ℕ → Bool := fun d => decide ((inst.a ^ d) % inst.N = 1)
  let xs : List ℕ :=
    ((euclidConvs o Q).map (·.den)).filter (fun d => decide (0 < d ∧ modPow inst.a d inst.N = 1))
  have hpos_xs : ∀ d ∈ xs, 0 < d := by
    intro d hd
    have hf := (List.mem_filter.mp hd).2
    exact (of_decide_eq_true hf).1
  obtain ⟨nTerm, hnTerm_lt, hnTerm⟩ := hT Q o ho
  have hlen_le_T : (euclidConvs o Q).length ≤ T Q := by
    have h1 := (gcf_terminatedAt_iff (a := o) hQ nTerm).mp hnTerm
    have h2 := euclidConvs_length_pos (a := o) hQ
    omega
  have hset_eq : xs.toFinset = orderCandidates T verify o Q := by
    ext d
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq,
      modPow_eq, orderCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range, verify]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hdp, hpow⟩
      obtain ⟨t, ht, hconv⟩ := mem_euclidConvs_exists o hQ c hc
      refine ⟨⟨t, lt_of_lt_of_le ht hlen_le_T, ?_⟩, hdp, hpow⟩
      have hcast : ((o : ℝ) / (Q : ℝ)) = (((o : ℚ) / (Q : ℚ) : ℚ) : ℝ) := by push_cast; rfl
      rw [hcast, real_convergent_eq_ratConvergent, hconv]
    · rintro ⟨⟨t, _, hden⟩, hdp, hpow⟩
      have hcast : ((o : ℝ) / (Q : ℝ)) = (((o : ℚ) / (Q : ℚ) : ℚ) : ℝ) := by push_cast; rfl
      rw [hcast, real_convergent_eq_ratConvergent] at hden
      exact ⟨⟨ratConvergent ((o : ℚ) / (Q : ℚ)) t, ratConvergent_mem_euclidConvs o hQ t, hden⟩,
        hdp, hpow⟩
  unfold execCFDecode OF_post
  change minPos xs = _
  rw [minPos_eq_finset_min' xs hpos_xs, hset_eq]

/-! ## 5. Exact-order soundness & hit-weight bridge -/

/-- Any positive return value `d` of `execCFDecode` is a multiple of `ord a N`. -/
theorem execCFDecode_dvd_of_pos (a N o Q : ℕ) (hgcd : Nat.gcd a N = 1)
    {d : ℕ} (hd : 0 < d) (h : execCFDecode a N o Q = d) :
    ord a N hgcd ∣ d := by
  let xs := ((euclidConvs o Q).map (·.den)).filter (fun k => decide (0 < k ∧ modPow a k N = 1))
  have hpos_xs : ∀ k ∈ xs, 0 < k := fun k hk => (of_decide_eq_true (List.mem_filter.mp hk).2).1
  have hmem : d ∈ xs := by
    change minPos xs = d at h
    rw [minPos_eq_finset_min' xs hpos_xs] at h
    split_ifs at h with hne
    · rw [← h]
      exact List.mem_toFinset.mp (Finset.min'_mem _ hne)
    · omega
  have hpow : (a ^ d) % N = 1 := by
    have hf := (of_decide_eq_true (List.mem_filter.mp hmem).2).2
    rwa [modPow_eq] at hf
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime a ((Nat.coprime_iff_gcd_eq_one).2 hgcd)
  have hz : ((a ^ d : ℕ) : ZMod N) = 1 := by
    calc ((a ^ d : ℕ) : ZMod N) = (((a ^ d) % N : ℕ) : ZMod N) := (ZMod.natCast_mod _ _).symm
      _ = 1 := by simp [hpow]
  have hu : u ^ d = 1 := by
    apply Units.ext
    simpa [u, ZMod.coe_unitOfCoprime] using hz
  exact orderOf_dvd_of_pow_eq_one hu

/-- On every `GoodOutcome o Q r` (with `r = ord inst.a inst.N`), `execCFDecode` returns exact `r`. -/
theorem execCFDecode_eq_ord_of_good (inst : ShorOrderFindingInstance) {o Q : ℕ}
    (hgood : GoodOutcome o Q (ord inst.a inst.N inst.coprime)) :
    execCFDecode inst.a inst.N o Q = ord inst.a inst.N inst.coprime := by
  have ho : o < Q := hgood.1
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le o) ho
  rw [execCFDecode_eq_OF_post inst hQ ho cfBound_complete]
  have hrpos : 0 < ord inst.a inst.N inst.coprime := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hNgt1 : 1 < inst.N := by
    have := inst.range.1; have := inst.range.2; omega
  have hverify : decide ((inst.a ^ ord inst.a inst.N inst.coprime) % inst.N = 1) = true :=
    decide_eq_true (pow_ord_mod_eq_one inst.a inst.N inst.coprime hNgt1)
  have hmem := hgood.order_mem_candidates cfBound cfBound_complete
    (fun d => decide ((inst.a ^ d) % inst.N = 1)) hrpos hverify
  refine OF_post_eq_of_mem_of_least cfBound _ hmem ?_
  intro d hd
  simp only [orderCandidates, Finset.mem_filter, decide_eq_true_eq] at hd
  exact ord_le_of_pow_mod_eq_one inst.a inst.N d inst.coprime hd.2.1 hd.2.2

/-- Exact-order hit indicator for the computable operational decoder. -/
noncomputable def execHitWeight (inst : ShorOrderFindingInstance) (Q : ℕ) : ℕ → ℝ :=
  hitWeight (fun o => execCFDecode inst.a inst.N o Q) (ord inst.a inst.N inst.coprime)

theorem execHitWeight_eq_hitWeight_OF_post (inst : ShorOrderFindingInstance) {Q : ℕ} (hQ : 0 < Q)
    {T : ℕ → ℕ} (hT : ContinuedFractionSearchComplete T) {o : ℕ} (ho : o < Q) :
    execHitWeight inst Q o =
      hitWeight (fun o => OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o Q)
        (ord inst.a inst.N inst.coprime) o := by
  unfold execHitWeight hitWeight
  dsimp only
  simp only [execCFDecode_eq_OF_post inst hQ ho hT]

theorem weightedSuccess_execHitWeight_eq (inst : ShorOrderFindingInstance) {Q : ℕ} (hQ : 0 < Q)
    {T : ℕ → ℕ} (hT : ContinuedFractionSearchComplete T) (p : ℕ → ℝ) :
    weightedSuccess Q (execHitWeight inst Q) p =
      weightedSuccess Q
        (hitWeight (fun o => OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o Q)
          (ord inst.a inst.N inst.coprime)) p := by
  unfold weightedSuccess
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [execHitWeight_eq_hitWeight_OF_post inst hQ hT o.isLt]

/-! ## 6. Concrete executable kernel checks on small Shor instances -/

/-- `N = 15, a = 2, r = 4, Q = 256`: `o = 64` (1/4) recovers exact order `4`. -/
theorem execCFDecode_15_64 : execCFDecode 2 15 64 256 = 4 := by decide +kernel

/-- `N = 21, a = 2, r = 6, Q = 512`: `o = 85` (≈ 1/6) recovers exact order `6`. -/
theorem execCFDecode_21_85 : execCFDecode 2 21 85 512 = 6 := by decide +kernel

/-- `N = 35, a = 2, r = 12, Q = 2048`: `o = 171` (≈ 1/12) recovers exact order `12`. -/
theorem execCFDecode_35_171 : execCFDecode 2 35 171 2048 = 12 := by decide +kernel

#print axioms modPow_eq
#print axioms cfBound_complete
#print axioms execCFDecode_eq_OF_post
#print axioms execCFDecode_dvd_of_pos
#print axioms execCFDecode_eq_ord_of_good
#print axioms weightedSuccess_execHitWeight_eq

end Shor.VE2.Native.Decoder
