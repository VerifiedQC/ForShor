import ForShor.Shared.PhaseProduct.Physical.Adder
import PhaseProduct.Physical.Interface
import PhaseProduct.ScaledAdd

namespace PhaseProduct.Physical.ScaledAdd

open PhaseProduct.Physical
abbrev Term := PhaseProduct.ScaledAdd.Term

variable {Q : Type}

/-- Unsigned little-endian decoding into mathematical integers. -/
def value (s : Bits Q) : List Q → ℤ
  | [] => 0
  | q :: qs => (if s q then 1 else 0) + 2 * value s qs

theorem value_bounds (s : Bits Q) (qs : List Q) :
    0 ≤ value s qs ∧ value s qs < (2 : ℤ)^qs.length := by
  induction qs with
  | nil => simp [value]
  | cons q qs ih =>
    cases h : s q <;> simp only [value, h, Bool.false_eq_true, ite_false, ite_true,
      List.length_cons, pow_succ] <;> omega

theorem value_congr {s t : Bits Q} (qs : List Q) (h : ∀ q ∈ qs, s q = t q) :
    value s qs = value t qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [value, h q (by simp), ih (fun j hj => h j (by simp [hj]))]

private theorem value_append (s : Bits Q) (xs ys : List Q) :
    value s (xs ++ ys) = value s xs + (2 : ℤ)^xs.length * value s ys := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih => simp only [List.cons_append, value, List.length_cons, pow_succ, ih]; ring

/-- One clean carry and two disjoint, internally injective views of equal width. -/
def Good (c : Q) (src dst : List Q) := src.length = dst.length ∧ (c :: (src ++ dst)).Nodup

def allowed (c : Q) (src dst : List Q) : Set Q := {q | q = c ∨ q ∈ src ∨ q ∈ dst}

variable [DecidableEq Q]

/-- Literal circuit contract. Only the modular arithmetic law needs zero entry carry.
The integer witness counts multiples of the destination modulus. -/
structure Spec (c : Q) (src dst : List Q) (coefficient : ℤ) (p : Circuit Q) : Prop where
  valid : Valid p
  supported : Supported p (allowed c src dst)
  zero (s : Bits Q) : (run p s).2 = 0
  frame (s : Bits Q) (q : Q) (hq : q ∉ dst) : (run p s).1 q = s q
  winding (s : Bits Q) (hc : s c = false) : ∃ n : ℤ,
    value (run p s).1 dst + (2 : ℤ)^dst.length * n = value s dst + coefficient * value s src

theorem Spec.modular {c : Q} {src dst : List Q} {a : ℤ} {p : Circuit Q}
    (H : Spec c src dst a p) (s : Bits Q) (hc : s c = false) :
    value (run p s).1 dst = (value s dst + a * value s src) % (2 : ℤ)^dst.length := by
  obtain ⟨n, hn⟩ := H.winding s hc
  rw [← hn, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (value_bounds _ _).1 (value_bounds _ _).2).symm

/-- Exact endpoint interpretation when the mathematical result fits the unsigned destination. -/
theorem Spec.exact_of_range {c : Q} {src dst : List Q} {a : ℤ} {p : Circuit Q}
    (H : Spec c src dst a p) (s : Bits Q) (hc : s c = false)
    (lo : 0 ≤ value s dst + a * value s src)
    (hi : value s dst + a * value s src < (2 : ℤ)^dst.length) :
    value (run p s).1 dst = value s dst + a * value s src := by
  rw [H.modular s hc, Int.emod_eq_of_lt lo hi]

theorem Spec.reference {R : Type} {c : Q} {src dst : List Q} {a : ℤ} {p : Circuit Q}
    (H : Spec c src dst a p) (ψ : Bits Q × R → ℂ) (s : Bits Q) (r : R) :
    evolve p H.valid ψ ((run p s).1,r) = ψ (s,r) := by
  rw [evolve_at, H.zero]
  simp [unitPhase, PhaseProduct.phase]

omit [DecidableEq Q] in
private theorem separated {c : Q} {src dst : List Q} (h : Good c src dst) :
    c ∉ src ∧ c ∉ dst ∧ src.Nodup ∧ dst.Nodup ∧ ∀ a ∈ src, ∀ b ∈ dst, a ≠ b := by
  simpa only [List.nodup_cons, List.mem_append, not_or, List.nodup_append, and_assoc] using h.2

omit [DecidableEq Q] in
private theorem addr_zip {xs ys : List Q} {q : Q} (hq : q ∈ Cuccaro.addr (xs.zip ys)) :
    q ∈ xs ∨ q ∈ ys := by
  obtain ⟨a,b,hab,e⟩ := hq
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  rcases e with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr hb

omit [DecidableEq Q] in
private theorem good_zip (c : Q) (xs ys : List Q) (cx : c ∉ xs) (cy : c ∉ ys)
    (hx : xs.Nodup) (hy : ys.Nodup) (apart : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) :
    Cuccaro.Good c (xs.zip ys) := by
  induction xs generalizing c ys with
  | nil => simp [Cuccaro.Good]
  | cons a xs ih =>
    cases ys with
    | nil => simp [Cuccaro.Good]
    | cons b ys =>
      obtain ⟨ax, nx⟩ := List.nodup_cons.mp hx
      obtain ⟨by', ny⟩ := List.nodup_cons.mp hy
      have ay : a ∉ ys := fun h => apart a (by simp) a (by simp [h]) rfl
      have bx : b ∉ xs := fun h => apart b (by simp [h]) b (by simp) rfl
      have cx' : c ∉ xs := fun h => cx (by simp [h])
      have cy' : c ∉ ys := fun h => cy (by simp [h])
      have tail := ih a ys ax ay nx ny
        (fun i hi j hj => apart i (by simp [hi]) j (by simp [hj]))
      exact ⟨fun e => cx (by simp [e]), fun e => cy (by simp [e]),
        apart a (by simp) b (by simp), fun h => (addr_zip h).elim cx' cy',
        fun h => (addr_zip h).elim ax ay, fun h => (addr_zip h).elim bx by', tail⟩

/-- Dropping the low destination wires implements the shift. Truncate the source
to the remaining width before pairing, with no copying or staging register. -/
def cells (src dst : List Q) (k : ℕ) : Cuccaro.Cells Q :=
  let high := dst.drop k
  (src.take high.length).zip high

def forward (c : Q) (src dst : List Q) (k : ℕ) : Circuit Q :=
  Cuccaro.up c (cells src dst k) ++ Cuccaro.down c (cells src dst k)

def termCircuit (c : Q) (src dst : List Q) (t : Term) : Circuit Q :=
  let p := forward c src dst t.shift
  if t.negative then inverse p else p

def program (c : Q) (src dst : List Q) : List Term → Circuit Q
  | [] => []
  | t :: ts => termCircuit c src dst t ++ program c src dst ts

omit [DecidableEq Q] in
private theorem word_value (f : Q × Q → Q) (s : Bits Q) (p : Cuccaro.Cells Q) :
    Cuccaro.word f s p = (value s (p.map f) : ℚ) := by
  induction p with
  | nil => simp [Cuccaro.word, value]
  | cons t ts ih =>
    cases hb : s (f t) <;> simp [Cuccaro.word, value, Cuccaro.bit, ih, hb]

private theorem forward_spec (c : Q) (src dst : List Q) (k : ℕ) (h : Good c src dst) :
    Spec c src dst ((2 : ℤ)^k) (forward c src dst k) := by
  let high := dst.drop k
  let low := dst.take k
  let x := src.take high.length
  let p := x.zip high
  obtain ⟨cx,cy,nx,ny,apart⟩ := separated h
  have highle : high.length ≤ src.length := by simp [high, h.1]
  have xlen : x.length = high.length := by simp [x, min_eq_left highle]
  have psize : p.length = high.length := by simp [p, xlen]
  have first : p.map Prod.fst = x := List.map_fst_zip xlen.le
  have second : p.map Prod.snd = high := List.map_snd_zip xlen.ge
  have good : Cuccaro.Good c p := good_zip c x high
    (fun hm => cx (List.mem_of_mem_take hm)) (fun hm => cy (List.mem_of_mem_drop hm))
    (nx.sublist (List.take_sublist ..)) (ny.sublist (List.drop_sublist ..))
    (fun a ha b hb => apart a (List.mem_of_mem_take ha) b (List.mem_of_mem_drop hb))
  have support := Cuccaro.supported c p (allowed c src dst) (Or.inl rfl)
    (fun q hq => (addr_zip hq).elim (fun hi => Or.inr (Or.inl (List.mem_of_mem_take hi)))
      (fun hi => Or.inr (Or.inr (List.mem_of_mem_drop hi))))
  have frame (s : Bits Q) (q : Q) (hq : q ∉ high) :
      (run (forward c src dst k) s).1 q = s q := by
    rw [forward, run_append]
    apply (Cuccaro.ripple c p s good).1
    intro j hj eq
    exact hq (eq ▸ (List.of_mem_zip (a := j.1) (b := j.2) hj).2)
  refine ⟨fun g hg => (List.mem_append.mp hg).elim ((Cuccaro.valid c p good).1 g)
    ((Cuccaro.valid c p good).2 g), fun g hg => (List.mem_append.mp hg).elim
    (support.1 g) (support.2 g), ?_, fun s q hq => frame s q (fun hm => hq (List.mem_of_mem_drop hm)), ?_⟩
  · intro s
    rw [forward, run_append]
    change (run (Cuccaro.up c p) s).2 + (run (Cuccaro.down c p) _).2 = 0
    rw [(Cuccaro.phases_zero c p s).1, (Cuccaro.phases_zero c p _).2, add_zero]
  · intro s hc
    let out := (run (forward c src dst k) s).1
    let mid := (run (Cuccaro.up c p) s).1
    let carry : ℤ := if mid (Cuccaro.tip c p) then 1 else 0
    have energy := (Cuccaro.ripple c p s good).2
    have carry_cast : Cuccaro.bit (mid (Cuccaro.tip c p)) = (carry : ℚ) := by
      cases hb : mid (Cuccaro.tip c p) <;> simp [Cuccaro.bit, carry, hb]
    have out_def : out = (run (Cuccaro.down c p) mid).1 := by simp [out,forward,run_append,p,x,high,cells,mid]
    change Cuccaro.word Prod.snd (run (Cuccaro.down c p) mid).1 p +
      (2 : ℚ)^p.length * Cuccaro.bit (mid (Cuccaro.tip c p)) =
      Cuccaro.word Prod.fst s p + Cuccaro.word Prod.snd s p + Cuccaro.bit (s c) at energy
    rw [← out_def, word_value, word_value, word_value, first, second, psize,
      carry_cast, hc] at energy
    simp only [Cuccaro.bit, Bool.false_eq_true, ite_false, add_zero] at energy
    have high_eq : value out high + (2 : ℤ)^high.length * carry = value s x + value s high := by
      exact_mod_cast energy
    have splitD : low ++ high = dst := List.take_append_drop .. 
    have fixedLow : value out low = value s low := by
      apply value_congr
      intro q hq
      exact frame s q (fun hh => (List.nodup_append.mp (splitD ▸ ny)).2.2 q hq q hh rfl)
    change ∃ n : ℤ, value out dst + _ * n = _
    by_cases hk : k ≤ dst.length
    · have llen : low.length = k := by simp [low, Nat.min_eq_left hk]
      have powers : (2 : ℤ)^dst.length = 2^k * 2^high.length := by
        rw [← pow_add]
        congr 1
        simp [high]
        omega
      have xsplit : x ++ src.drop high.length = src := List.take_append_drop ..
      have Dx (t : Bits Q) : value t dst = value t low + 2^k * value t high := by
        have hs := value_append t low high
        rwa [splitD, llen] at hs
      have Sx : value s src = value s x + 2^high.length * value s (src.drop high.length) := by
        have hs := value_append s x (src.drop high.length)
        rwa [xsplit, xlen] at hs
      refine ⟨carry + value s (src.drop high.length), ?_⟩
      rw [Dx, Dx, fixedLow, Sx, powers]
      linear_combination (2:ℤ)^k * high_eq
    · have empty : high = [] := List.drop_eq_nil_of_le (by omega)
      have fixed : value out dst = value s dst := value_congr dst
        (fun q _ => frame s q (by simp [empty]))
      have powers : (2 : ℤ)^k = 2^dst.length * 2^(k-dst.length) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : dst.length ≤ k)]
      exact ⟨2^(k-dst.length) * value s src, by rw [fixed, powers]; ring⟩

/-- Inverting a certified arithmetic circuit negates its coefficient. -/
theorem Spec.negate {c : Q} {src dst : List Q} {a : ℤ} {p : Circuit Q}
    (H : Spec c src dst a p) (h : Good c src dst) : Spec c src dst (-a) (inverse p) := by
  have cancel (s : Bits Q) : run p (run (inverse p) s).1 = (s,-(run (inverse p) s).2) := by
    simpa only [inverse_inverse] using run_inverse (inverse_valid H.valid) s
  have frame (s : Bits Q) (q : Q) (hq : q ∉ dst) : (run (inverse p) s).1 q = s q := by
    simpa only [cancel] using (H.frame (run (inverse p) s).1 q hq).symm
  refine ⟨inverse_valid H.valid, ?_, ?_, frame, ?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    have hu' := H.supported u (List.mem_reverse.mp hu)
    cases u <;> exact hu'
  · intro s
    have z := H.zero (run (inverse p) s).1
    simpa only [cancel, neg_eq_zero] using z
  · intro s hc
    obtain ⟨_, cy, _, _, apart⟩ := separated h
    let back := (run (inverse p) s).1
    have cb : back c = false := (frame s c cy).trans hc
    obtain ⟨n,hn⟩ := H.winding back cb
    have restored : (run p back).1 = s := congrArg Prod.fst (cancel s)
    have fromSrc : value back src = value s src := value_congr src
      (fun q hq => frame s q (fun hm => apart q hq q hm rfl))
    rw [restored, fromSrc] at hn
    exact ⟨-n, by change value back dst + _ = _; linear_combination -hn⟩

private theorem Spec.then {c : Q} {src dst : List Q} {a b : ℤ} {p u : Circuit Q}
    (H : Spec c src dst a p) (U : Spec c src dst b u) (h : Good c src dst) :
    Spec c src dst (a+b) (p ++ u) := by
  obtain ⟨_, cy, _, _, apart⟩ := separated h
  refine ⟨fun g hg => (List.mem_append.mp hg).elim (H.valid g) (U.valid g),
    fun g hg => (List.mem_append.mp hg).elim (H.supported g) (U.supported g), ?_, ?_, ?_⟩
  · intro s
    simp only [run_append, H.zero, U.zero, add_zero]
  · intro s q hq
    simp only [run_append, U.frame _ q hq, H.frame _ q hq]
  · intro s hc
    let m := (run p s).1
    have cm : m c = false := (H.frame s c cy).trans hc
    obtain ⟨n,hn⟩ := H.winding s hc
    obtain ⟨k,hk⟩ := U.winding m cm
    have kept : value m src = value s src := value_congr src
      (fun q hq => H.frame s q (fun hm => apart q hq q hm rfl))
    rw [kept] at hk
    change value m dst + _ = _ at hn
    refine ⟨n+k, ?_⟩
    rw [run_append]
    change value (run u m).1 dst + _ = _
    linear_combination hn + hk

theorem term_spec (c : Q) (src dst : List Q) (t : Term) (h : Good c src dst) :
    Spec c src dst t.value (termCircuit c src dst t) := by
  cases t with
  | mk neg k =>
    cases neg
    · exact forward_spec c src dst k h
    · exact (forward_spec c src dst k h).negate h

/-- Signed powers are executed in precisely the supplied order. -/
theorem program_spec (c : Q) (src dst : List Q) (ts : List Term) (h : Good c src dst) :
    Spec c src dst (PhaseProduct.ScaledAdd.coefficient ts) (program c src dst ts) := by
  induction ts with
  | nil =>
    refine ⟨by simp [program,Valid], by simp [program,Supported], fun _ => rfl,
      fun _ _ _ => rfl, ?_⟩
    intro s _
    exact ⟨0, by simp [program, PhaseProduct.ScaledAdd.coefficient]⟩
  | cons t ts ih => exact (term_spec c src dst t h).then ih h

/-- A physical provider packages distinct views and a literal circuit with its certificate.
The contract is independent of the way in which this provider was selected. -/
structure Provider (c : Q) (src dst : List Q) (coefficient : ℤ) where
  layout : Good c src dst
  circuit : Circuit Q
  certificate : Spec c src dst coefficient circuit

def shiftAdd (c : Q) (src dst : List Q) (h : Good c src dst) {a : ℤ}
    (schedule : PhaseProduct.ScaledAdd.Provider a) : Provider c src dst a where
  layout := h
  circuit := program c src dst schedule.terms
  certificate := by simpa only [schedule.valid] using program_spec c src dst schedule.terms h

/-- A nontrivial ordered expansion using both addition and subtraction. -/
def three : PhaseProduct.ScaledAdd.Provider 3 :=
  ⟨[⟨false,2⟩, ⟨true,0⟩], by decide⟩

#print axioms program_spec
#print axioms Spec.exact_of_range
#print axioms Spec.reference
#print axioms shiftAdd

end PhaseProduct.Physical.ScaledAdd
