import ForShor.Shared.PhaseProduct.Physical.Circuit

namespace PhaseProduct.Physical.Cuccaro

open PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

abbrev Cells (Q : Type) := List (Q × Q)

def maj (c a b : Q) : Circuit Q := [.cx a b, .cx a c, .ccx c b a]

def uma (c a b : Q) : Circuit Q := [.ccx c b a, .cx a c, .cx c b]

def up (c : Q) : Cells Q → Circuit Q
  | [] => []
  | (a,b) :: p => maj c a b ++ up a p

def down (c : Q) : Cells Q → Circuit Q
  | [] => []
  | (a,b) :: p => down a p ++ uma c a b

def tip (c : Q) : Cells Q → Q
  | [] => c
  | (a,_) :: p => tip a p

def addr (p : Cells Q) : Set Q := {q | ∃ a b, (a,b) ∈ p ∧ (q = a ∨ q = b)}

omit [DecidableEq Q] in
@[simp] theorem addr_nil : addr ([] : Cells Q) = ∅ := by ext; simp [addr]

omit [DecidableEq Q] in
@[simp] theorem mem_addr_cons (q a b : Q) (p : Cells Q) :
    q ∈ addr ((a,b)::p) ↔ q = a ∨ q = b ∨ q ∈ addr p := by
  simp only [addr, Set.mem_ofPred_eq, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨i,j, h, hq⟩
    rcases h with ⟨rfl,rfl⟩ | h
    · tauto
    · exact Or.inr (Or.inr ⟨i,j,h,hq⟩)
  · rintro (h | h | ⟨i,j,h,hq⟩)
    · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,Or.inl h⟩
    · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,Or.inr h⟩
    · exact ⟨i,j,Or.inr h,hq⟩

/-- Distinct physical wires at every ripple stage, including the incoming carry. -/
def Good (c : Q) : Cells Q → Prop
  | [] => True
  | (a,b)::p => c ≠ a ∧ c ≠ b ∧ a ≠ b ∧ c ∉ addr p ∧
      a ∉ addr p ∧ b ∉ addr p ∧ Good a p

def bit (b : Bool) : ℚ := if b then 1 else 0

def word (f : Q × Q → Q) (s : Bits Q) : Cells Q → ℚ
  | [] => 0
  | t :: ts => bit (s (f t)) + 2 * word f s ts

omit [DecidableEq Q] in
theorem word_congr (f : Q × Q → Q) (p : Cells Q) {s t : Bits Q}
    (h : ∀ k ∈ p, s (f k) = t (f k)) : word f s p = word f t p := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    simp only [word, h k (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem maj_local (s : Bits Q) (c a b : Q) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    let m := (run (maj c a b) s).1
    m c = xor (s a) (s c) ∧ m b = xor (s a) (s b) ∧
    bit (xor (xor (s a) (s b)) (s c)) + 2 * bit (m a) =
      bit (s a) + bit (s b) + bit (s c) := by
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
    norm_num [maj, run, Gate.step, Gate.angle, hca,hcb,hab,
      Ne.symm hca, Ne.symm hcb, Ne.symm hab, ha,hb,hc,bit]

theorem maj_uma_local (s r : Bits Q) (c a b : Q) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hc : r c = (run (maj c a b) s).1 c)
    (ha : r a = (run (maj c a b) s).1 a)
    (hb : r b = (run (maj c a b) s).1 b) :
    let o := (run (uma c a b) r).1
    o c = s c ∧ o a = s a ∧ o b = xor (xor (s a) (s b)) (s c) := by
  cases ea : s a <;> cases eb : s b <;> cases ec : s c <;>
    simp [uma, maj, run, Gate.step, Gate.angle, ha,hb,hc,hca,hcb,hab,
      Ne.symm hca, Ne.symm hcb, Ne.symm hab, ea,eb,ec]

theorem maj_other (s : Bits Q) (c a b q : Q) (hc : q ≠ c) (ha : q ≠ a) (hb : q ≠ b) :
    (run (maj c a b) s).1 q = s q := by
  simp [maj, run, Gate.step, hc,ha,hb]

theorem uma_other (s : Bits Q) (c a b q : Q) (hc : q ≠ c) (ha : q ≠ a) (hb : q ≠ b) :
    (run (uma c a b) s).1 q = s q := by
  simp [uma, run, Gate.step, hc,ha,hb]

omit [DecidableEq Q] in
private theorem fst_mem {p : Cells Q} {j : Q × Q} (hj : j ∈ p) : j.1 ∈ addr p :=
  ⟨j.1,j.2,by simpa using hj,Or.inl rfl⟩
omit [DecidableEq Q] in
private theorem snd_mem {p : Cells Q} {j : Q × Q} (hj : j ∈ p) : j.2 ∈ addr p :=
  ⟨j.1,j.2,by simpa using hj,Or.inr rfl⟩

/-- Between sweeps the last source wire holds the outgoing carry. The completed
adder writes only destination bits. The integer identity includes the incoming
carry with coefficient one and the exposed carry with weight 2^width. -/
theorem ripple (c : Q) (p : Cells Q) (s : Bits Q) (h : Good c p) :
    let mid := (run (up c p) s).1
    let out := (run (down c p) mid).1
    (∀ q, (∀ j ∈ p, q ≠ j.2) → out q = s q) ∧
    word Prod.snd out p + (2:ℚ)^p.length * bit (mid (tip c p)) =
      word Prod.fst s p + word Prod.snd s p + bit (s c) := by
  induction p generalizing c s with
  | nil => simp [up,down,tip,word]
  | cons k p ih =>
    rcases k with ⟨a,b⟩
    obtain ⟨hca,hcb,hab,hc,ha,hb,ht⟩ := h
    let m := (run (maj c a b) s).1
    let mid := (run (up a p) m).1
    let r := (run (down a p) mid).1
    let o := (run (uma c a b) r).1
    obtain ⟨frame, energy⟩ := ih a m ht
    change word Prod.snd r p + _ * bit (mid _) = _ at energy
    have stable (q : Q) (hq : q ∉ addr p) : r q = m q :=
      frame q (fun j hj e => hq (e ▸ snd_mem hj))
    obtain ⟨oc,oa,ob⟩ := maj_uma_local s r c a b hca hcb hab
      (stable c hc) (stable a ha) (stable b hb)
    have after (q : Q) (hq : q ∈ addr p) : o q = r q :=
      uma_other r c a b q (fun e => hc (e ▸ hq)) (fun e => ha (e ▸ hq)) (fun e => hb (e ▸ hq))
    have before (q : Q) (hq : q ∈ addr p) : m q = s q :=
      maj_other s c a b q (fun e => hc (e ▸ hq)) (fun e => ha (e ▸ hq)) (fun e => hb (e ▸ hq))
    have oframe (q : Q) (hq : ∀ j ∈ (a,b)::p, q ≠ j.2) : o q = s q := by
      by_cases ec : q = c
      · simpa [ec] using oc
      by_cases ea : q = a
      · simpa [ea] using oa
      have eb := hq (a,b) (by simp)
      exact (uma_other r c a b q ec ea eb).trans ((frame q (fun j hj => hq j (by simp [hj]))).trans
        (maj_other s c a b q ec ea eb))
    simp only [up,down,run_append,tip,List.length_cons,word]
    change (∀ q, _ → o q = s q) ∧ bit (o b) + 2 * word Prod.snd o p +
      2^(p.length+1) * bit (mid (tip a p)) = _ 
    refine ⟨oframe, ?_⟩
    change o b = _ at ob
    rw [word_congr Prod.snd p (fun j hj => after j.2 (snd_mem hj)), ob,pow_succ]
    rw [word_congr Prod.fst p (fun j hj => before j.1 (fst_mem hj)),
        word_congr Prod.snd p (fun j hj => before j.2 (snd_mem hj))] at energy
    have localSum := (maj_local s c a b hca hcb hab).2.2
    change _ + 2 * bit (m a) = _ at localSum
    linear_combination 2 * energy + localSum

theorem phases_zero (c : Q) (p : Cells Q) (s : Bits Q) :
    (run (up c p) s).2 = 0 ∧ (run (down c p) s).2 = 0 := by
  induction p generalizing c s with
  | nil => simp [up,down]
  | cons k p ih =>
    rcases k with ⟨a,b⟩
    simp [up, down, run_append, maj, uma, run, Gate.angle, (ih a _).1, (ih a _).2]

omit [DecidableEq Q] in
theorem valid (c : Q) (p : Cells Q) (h : Good c p) : Valid (up c p) ∧ Valid (down c p) := by
  induction p generalizing c with
  | nil => simp [up,down,Valid]
  | cons k p ih =>
    rcases k with ⟨a,b⟩
    obtain ⟨hca,hcb,hab,_,_,_,ht⟩ := h
    obtain ⟨hu,hd⟩ := ih a ht
    simp only [Valid] at *
    constructor <;> intro g hg
    · rcases List.mem_append.mp hg with hg | hg
      · simp only [maj,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl <;> simp [Gate.Valid,hca,hcb,hab,Ne.symm hca,Ne.symm hab]
      · exact hu g hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hd g hg
      · simp only [uma,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl <;> simp [Gate.Valid,hca,hcb,Ne.symm hca,Ne.symm hab]

omit [DecidableEq Q] in
theorem supported (c : Q) (p : Cells Q) (A : Set Q) (hc : c ∈ A)
    (hp : addr p ⊆ A) : Supported (up c p) A ∧ Supported (down c p) A := by
  induction p generalizing c with
  | nil => simp [up,down,Supported]
  | cons k p ih =>
    rcases k with ⟨a,b⟩
    have ha : a ∈ A := hp (by simp)
    have hb : b ∈ A := hp (by simp)
    obtain ⟨hu,hd⟩ := ih a ha (fun q hq => hp (by simp [hq]))
    constructor <;> intro g hg
    · rcases List.mem_append.mp hg with hg|hg
      · simp only [maj,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl <;> simp [Gate.address,Set.insert_subset_iff,ha,hb,hc]
      · exact hu g hg
    · rcases List.mem_append.mp hg with hg|hg
      · exact hd g hg
      · simp only [uma,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl <;> simp [Gate.address,Set.insert_subset_iff,ha,hb,hc]

end PhaseProduct.Physical.Cuccaro
