import ForShor.Shared.PhaseProduct.Core

namespace PhaseProduct.Physical

abbrev Bits (Q : Type) := Q → Bool

inductive Gate (Q : Type) where
  | x (t : Q)
  | cx (c t : Q)
  | ccx (a b t : Q)
  | phase (t : Q) (angle : ℚ)
  deriving DecidableEq

abbrev Circuit (Q : Type) := List (Gate Q)
variable {Q : Type}

def Gate.Valid : Gate Q → Prop
  | .cx c t => c ≠ t
  | .ccx a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t
  | _ => True

def Gate.address : Gate Q → Set Q
  | .x t | .phase t _ => {t}
  | .cx c t => {c,t}
  | .ccx a b t => {a,b,t}

def Valid (p : Circuit Q) := ∀ g ∈ p, g.Valid
def Supported (p : Circuit Q) (A : Set Q) := ∀ g ∈ p, g.address ⊆ A

def Gate.step [DecidableEq Q] (g : Gate Q) (s : Bits Q) : Bits Q :=
  match g with
  | .x t => Function.update s t (!s t)
  | .cx c t => Function.update s t (xor (s c) (s t))
  | .ccx a b t => Function.update s t (xor (s a && s b) (s t))
  | .phase _ _ => s

def Gate.angle (g : Gate Q) (s : Bits Q) : ℚ :=
  match g with
  | .phase t v => if s t then v else 0
  | _ => 0

def Gate.inv : Gate Q → Gate Q
  | .phase t v => .phase t (-v)
  | g => g

variable [DecidableEq Q]

def run : Circuit Q → Bits Q → Bits Q × ℚ
  | [], s => (s,0)
  | g :: p, s =>
    let r := run p (g.step s)
    (r.1, g.angle s + r.2)

@[simp] theorem run_nil (s : Bits Q) : run [] s = (s,0) := rfl
theorem run_cons (g : Gate Q) (p : Circuit Q) (s : Bits Q) :
    run (g :: p) s = ((run p (g.step s)).1, g.angle s + (run p (g.step s)).2) := rfl
theorem run_append (p q : Circuit Q) (s : Bits Q) :
    run (p ++ q) s = ((run q (run p s).1).1, (run p s).2 + (run q (run p s).1).2) := by
  induction p generalizing s with
  | nil => simp
  | cons g p ih => simp only [List.cons_append, run_cons, ih, add_assoc]

theorem Gate.step_inv (g : Gate Q) (h : g.Valid) (s : Bits Q) : g.inv.step (g.step s) = s := by
  cases g with
  | phase => rfl
  | x t =>
    funext q
    by_cases e : q = t <;> simp [Gate.step, Gate.inv, e]
  | cx c t =>
    change c ≠ t at h
    funext q
    by_cases e : q = t <;> simp [Gate.step, Gate.inv, e,h]
  | ccx a b t =>
    obtain ⟨_,ha,hb⟩ := h
    funext q
    by_cases e : q = t <;> simp [Gate.step, Gate.inv, e,ha,hb]

theorem Gate.angle_inv (g : Gate Q) (s : Bits Q) :
    g.inv.angle (g.step s) = -g.angle s := by
  cases g with
  | phase t v => cases hs : s t <;> simp [Gate.inv, Gate.step, Gate.angle, hs]
  | _ => simp [Gate.inv, Gate.angle]

def inverse (p : Circuit Q) : Circuit Q := p.reverse.map Gate.inv

omit [DecidableEq Q] in
@[simp] theorem inverse_cons (g : Gate Q) (p : Circuit Q) :
    inverse (g :: p) = inverse p ++ [g.inv] := by simp [inverse]
omit [DecidableEq Q] in
@[simp] theorem Gate.inv_inv (g : Gate Q) : g.inv.inv = g := by cases g <;> simp [Gate.inv]
omit [DecidableEq Q] in
@[simp] theorem inverse_inverse (p : Circuit Q) : inverse (inverse p) = p := by
  simp [inverse, List.map_reverse, List.map_map, Function.comp_def]
omit [DecidableEq Q] in
theorem inverse_valid {p : Circuit Q} (h : Valid p) : Valid (inverse p) := by
  intro g hg
  simp only [inverse, List.mem_map, List.mem_reverse] at hg
  obtain ⟨u, hu, rfl⟩ := hg
  have H := h u hu
  cases u <;> exact H

theorem run_inverse {p : Circuit Q} (h : Valid p) (s : Bits Q) :
    run (inverse p) (run p s).1 = (s,-(run p s).2) := by
  induction p generalizing s with
  | nil => simp [inverse]
  | cons g p ih =>
    have H := ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) (g.step s)
    have hg := h g (List.mem_cons_self ..)
    simp only [inverse_cons, run_cons, run_append, H, run_nil, add_zero,
      Gate.step_inv g hg, Gate.angle_inv, neg_add_rev]

theorem Gate.frame (g : Gate Q) (s : Bits Q) {q : Q} (h : q ∉ g.address) :
    g.step s q = s q := by
  cases g <;> simp_all [Gate.address, Gate.step]

theorem run_frame {p : Circuit Q} {A : Set Q} (h : Supported p A) (s : Bits Q)
    {q : Q} (hq : q ∉ A) : (run p s).1 q = s q := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    exact (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) (g.step s)).trans
      (g.frame s (fun hm => hq (h g (List.mem_cons_self ..) hm)))

end PhaseProduct.Physical
