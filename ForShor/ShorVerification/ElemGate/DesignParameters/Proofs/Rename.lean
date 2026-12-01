import ForShor.ShorVerification.ElemGate.DesignParameters.Statement

/-!
# The two designs commute with renaming

Each circuit and program the designs are built from, given qubits renamed by `ρ`, is the original renamed by `ρ`:
`ripple_rename` and `cuccaroAdd_rename` for the Cuccaro adder, `gidneyRipple_rename`, `gidneyAdd_rename` and
`gidneySub_rename` for Gidney's, and `borrowNegate_rename` for the negation of both. Gidney's ripple names each
classical bit after a qubit, so its classical bits are renamed by the same map.
-/

namespace Shor

open ElemGate

variable {ρ : ℕ → ℕ}

@[simp] theorem Reg.qubits_rename (hρ : Function.Injective ρ) (r : Reg) : (r.rename hρ).qubits = r.qubits.map ρ :=
  rfl

@[simp] theorem Reg.width_rename (hρ : Function.Injective ρ) (r : Reg) : (r.rename hρ).width = r.width :=
  List.length_map _

theorem Reg.take_rename (hρ : Function.Injective ρ) (r : Reg) (n : ℕ) :
    (r.rename hρ).take n = (r.take n).rename hρ := by
  cases r; simp [Reg.take, Reg.rename, List.map_take]

theorem Reg.drop_rename (hρ : Function.Injective ρ) (r : Reg) (n : ℕ) :
    (r.rename hρ).drop n = (r.drop n).rename hρ := by
  cases r; simp [Reg.drop, Reg.rename, List.map_drop]

theorem adjIf_rename (inv : Bool) (E : ElemGate) : (E.adjIf inv).rename ρ = (E.rename ρ).adjIf inv := by
  cases inv <;> rfl

theorem ripple_rename : ∀ (c : ℕ) (ts ss : List ℕ),
    ripple (ρ c) (ts.map ρ) (ss.map ρ) = (ripple c ts ss).rename ρ
  | c, t :: ts, s :: ss => by
    simp only [List.map_cons, ripple, ripple_rename s ts ss]; rfl
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem cuccaroAdd_rename (hρ : Function.Injective ρ) (a b anc : Reg) :
    cuccaroAdd (a.rename hρ) (b.rename hρ) (anc.rename hρ) = (cuccaroAdd a b anc).rename ρ := by
  unfold cuccaroAdd
  simp only [Reg.qubits_rename]
  cases anc.qubits with
  | nil => rfl
  | cons c _ => exact ripple_rename c a.qubits b.qubits

theorem seqList_map_rename {α : Type*} (f : α → ElemGate) (g : α → ElemGate) (hfg : ∀ x, f x = (g x).rename ρ) :
    ∀ l : List α, seqList (l.map f) = (seqList (l.map g)).rename ρ
  | [] => rfl
  | x :: l => by simp only [List.map_cons, seqList, hfg x, seqList_map_rename f g hfg l]; rfl

theorem xAll_rename (l : List ℕ) : xAll (l.map ρ) = (xAll l).rename ρ := by
  unfold xAll
  rw [List.map_map]
  exact seqList_map_rename (X ∘ ρ) X (fun _ => rfl) l

theorem toffoliLadder_rename (x : ℕ) : ∀ cs ns : List ℕ,
    toffoliLadder (ρ x) (cs.map ρ) (ns.map ρ) = (toffoliLadder x cs ns).rename ρ
  | [], _ => rfl
  | [_], [] => rfl
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => rfl
  | c :: c' :: cs, n :: n' :: ns => by
    have ih := toffoliLadder_rename x (c' :: cs) (n' :: ns)
    simp only [List.map_cons] at ih ⊢
    simp only [toffoliLadder, ih]
    rfl

theorem mcx_rename (xs hs : List ℕ) (t : ℕ) : mcx (xs.map ρ) (hs.map ρ) (ρ t) = (mcx xs hs t).rename ρ := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: c :: cs =>
    simp only [List.map_cons, mcx, List.length_map, ← List.map_take]
    rw [← List.map_cons, toffoliLadder_rename, ← List.map_cons, toffoliLadder_rename]
    rfl

theorem addBit_rename (E : ElemGate) (c : ℕ) (ts ss : List ℕ) :
    addBit (E.rename ρ) (ρ c) (ts.map ρ) (ss.map ρ) = (addBit E c ts ss).rename ρ := by
  simp only [addBit, xAll_rename, ripple_rename]
  rfl

theorem increment_rename (ts : List ℕ) (c : ℕ) (pad : List ℕ) :
    increment (ts.map ρ) (ρ c) (pad.map ρ) = (increment ts c pad).rename ρ := by
  simp only [increment, List.length_map, ← List.map_take, ← List.map_drop, ← List.map_append, mcx_rename]
  rw [show ElemGate.X (ρ c) = (ElemGate.X c).rename ρ from rfl, addBit_rename, addBit_rename]
  rfl

theorem borrowNegate_rename (hρ : Function.Injective ρ) (r anc : Reg) :
    borrowNegate (r.rename hρ) (anc.rename hρ) = (borrowNegate r anc).rename ρ := by
  unfold borrowNegate
  simp only [Reg.qubits_rename]
  cases anc.qubits with
  | nil => rfl
  | cons c pad =>
    show ElemGate.seq (xAll (r.qubits.map ρ)) (increment (r.qubits.map ρ) (ρ c) (pad.map ρ)) = _
    rw [xAll_rename, increment_rename]
    rfl

theorem uncomputeAnd_rename (a b t c : ℕ) :
    uncomputeAnd (ρ a) (ρ b) (ρ t) (ρ c) = (uncomputeAnd a b t c).rename ρ := rfl

theorem gidneyRipple_rename : ∀ (c : ℕ) (ts ss ks : List ℕ),
    gidneyRipple (ρ c) (ts.map ρ) (ss.map ρ) (ks.map ρ) = (gidneyRipple c ts ss ks).rename ρ
  | c, [t], [s], ks => by simp only [List.map_cons, List.map_nil, gidneyRipple]; rfl
  | c, t :: t' :: ts, s :: s' :: ss, k :: ks => by
    have ih := gidneyRipple_rename k (t' :: ts) (s' :: ss) ks
    simp only [List.map_cons] at ih ⊢
    simp only [gidneyRipple, ih]
    rfl
  | _, [], _, _ => rfl
  | _, [_], [], _ => rfl
  | _, [_], _ :: _ :: _, _ => rfl
  | _, _ :: _ :: _, [], _ => rfl
  | _, _ :: _ :: _, [_], _ => rfl
  | _, _ :: _ :: _, _ :: _ :: _, [] => rfl

theorem gidneyAdd_rename (hρ : Function.Injective ρ) (a b anc : Reg) :
    gidneyAdd (a.rename hρ) (b.rename hρ) (anc.rename hρ) = (gidneyAdd a b anc).rename ρ := by
  unfold gidneyAdd
  simp only [Reg.qubits_rename]
  cases anc.qubits with
  | nil => rfl
  | cons c ks => exact gidneyRipple_rename c a.qubits b.qubits ks

theorem gidneySub_rename (hρ : Function.Injective ρ) (a b anc : Reg) :
    gidneySub (a.rename hρ) (b.rename hρ) (anc.rename hρ) = (gidneySub a b anc).rename ρ := by
  simp only [gidneySub, gidneyAdd_rename, Reg.qubits_rename, xAll_rename]
  rfl

end Shor
