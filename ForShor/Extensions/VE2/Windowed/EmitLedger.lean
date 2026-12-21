import ForShor.Extensions.VE2.Windowed.EmitDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

variable (ρ : ℕ → ℕ) (p : NProg)

theorem relabel_fields (o : NOp) :
    (relabel ρ o).qubits = o.qubits.map ρ ∧
    (relabel ρ o).tcost = o.tcost ∧ (relabel ρ o).numMeas = o.numMeas := by
  induction o with
  | When f o ih => exact ih
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem mapped_counts :
    (mapped ρ p).map NOp.numMeas = p.map NOp.numMeas ∧
    (mapped ρ p).tcost = p.tcost ∧ (mapped ρ p).numMeas = p.numMeas := by
  have hm : NOp.numMeas ∘ relabel ρ = NOp.numMeas :=
    funext fun o => (relabel_fields ρ o).2.2
  have ht : NOp.tcost ∘ relabel ρ = NOp.tcost :=
    funext fun o => (relabel_fields ρ o).2.1
  simp only [mapped, NProg.tcost, NProg.numMeas, List.map_map, hm, ht, and_self]

theorem mapped_within {S T : ℕ → Prop} (hp : Within S p)
    (hρ : ∀ q, S q → T (ρ q)) : Within T (mapped ρ p) := by
  unfold mapped
  apply within_map
  intro o ho q hq
  rw [(relabel_fields ρ o).1] at hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact hρ a (hp o ho a ha)

private theorem heap56_realized : Realized Leaf.rec56.τ 77 117 heap56 := by
  rw [heap56_def]
  exact (GeneralLeaf.direct_realized Leaf.rec56.τ 77 117 (by decide)).1

theorem local56_within : Within (fun q => q < C + 64) (GeneralLeaf.program 77 117 heap56) := by
  exact (GeneralLeaf.program_ledger 77 117 heap56 Leaf.rec56.τ 77 (by decide) (by decide)
    heap56_realized).1

attribute [local irreducible] C

variable (R : RunLayout) (extras : List ℕ)

theorem physical56_within (hw : R.FixedHardware) :
    Within (fun q => q ∈ R.allQubits ++ (paid R extras).qubits) (physical56 R extras) := by
  have hg : Within (fun q => q ∈ R.allQubits ++ (paid R extras).qubits) (gatherP R extras) := by
    change Within _ (copies 144 (controls R) (targets R extras))
    unfold copies
    apply within_map
    intro k hk q hq
    have lt := List.mem_range.mp hk
    have slot : dst heap56 k ∈ helperSlots := Or.inl (dst_bound k lt)
    simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    apply List.mem_append.mpr
    rcases hq with rfl | rfl
    · exact Or.inl (controls_mem R hw k lt)
    · exact Or.inr ((helper_bij R extras).1 slot)
  unfold RunLayout.FixedHardware at hw
  unfold physical56
  refine within_append (within_append hg (mapped_within (place R extras) _ local56_within ?_))
    (within_adj hg)
  intro q hq
  have mem : place R extras q ∈ (paid R extras).qubits ++ R.cat.qubits :=
    (place_bij R extras hw.cat).1 (show q ∈ Set.Iio (C + 64) from hq)
  rcases List.mem_append.mp mem with hp | hc
  · exact List.mem_append.mpr (Or.inr hp)
  · simp [RunLayout.allQubits, hc]

private theorem copy_counts (c t : Wires) (l : List ℕ) :
    let g : NProg := l.map fun i => NOp.cx (c i) (t i)
    g.tcost = 0 ∧ g.numMeas = 0 ∧ (NProg.adj g).tcost = 0 ∧ (NProg.adj g).numMeas = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i l ih =>
    simp only [NProg.tcost, NProg.numMeas, NProg.adj, List.map_cons, List.reverse_cons,
      List.map_append, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      NOp.adjOp, NOp.tcost, NOp.numMeas, zero_add, add_zero] at ih ⊢
    exact ih

theorem physical56_counts :
    let p := GeneralLeaf.program 77 117 heap56
    let e := physical56 R extras
    e.length = p.length + 288 ∧ e.tcost = p.tcost ∧ e.numMeas = p.numMeas := by
  intro p e
  let g := gatherP R extras
  have len : g.length = 144 := by
    change (copies 144 (controls R) (targets R extras)).length = 144
    simp [copies]
  have costs : g.tcost = 0 ∧ g.numMeas = 0 ∧ (NProg.adj g).tcost = 0 ∧
      (NProg.adj g).numMeas = 0 := copy_counts (controls R) (targets R extras) (List.range 144)
  obtain ⟨gt, gm, atc, am⟩ := costs
  obtain ⟨_, mt, mm⟩ := mapped_counts (place R extras) p
  have he : e = g ++ mapped (place R extras) p ++ NProg.adj g := rfl
  rw [he]
  constructor
  · simp only [List.length_append, mapped, NProg.adj, List.length_map, List.length_reverse, len]
    omega
  · simp only [NProg.tcost_append, NProg.numMeas_append, gt, gm, atc, am, mt, mm,
      zero_add, add_zero, and_self]

#print axioms relabel_fields
#print axioms mapped_counts
#print axioms mapped_within
#print axioms local56_within
#print axioms physical56_within
#print axioms physical56_counts

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
