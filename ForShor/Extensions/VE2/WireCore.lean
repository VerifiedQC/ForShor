import ForShor.Extensions.VE2.WireDefs
open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Wired
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x y z : qs.Basis} {n m b : ℕ}

-- WireCore
theorem idle (h : Clean n x) : Good qs n n [] 0 x x := by
  exact ⟨le_rfl, ⟨LowerGateClass.evalL_id _, trivial, trivial⟩, pure_nil,
    by simp, within_nil _, fun _ _ => rfl, h, rfl, rfl, rfl, rfl⟩

theorem Good.join {p q : NProg} {a d : ℕ} (h : Good qs n m p a x y)
    (g : Good qs m b q d y z) : Good qs n b (p ++ q) (a+d) x z := by
  refine ⟨le_trans h.mono g.mono, EncodeY.Runs.append h.run g.run,
    pure_append h.pure g.pure, ?_, ?_, ?_, g.clean, ?_, ?_, ?_, ?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with hp | hq
    · exact h.cl o hp
    · exact g.cl o hq
  · exact within_append (within_mono (fun _ ht => lt_of_lt_of_le ht g.mono) h.bound) g.bound
  · intro i hi
    rcases hi with lo | hi
    · exact (g.frame i (Or.inl (lt_of_lt_of_le lo h.mono))).trans (h.frame i (Or.inl lo))
    · exact (g.frame i (Or.inr hi)).trans (h.frame i (Or.inr (le_trans g.mono hi)))
  · rw [NProg.tcost_append, h.t, g.t, Nat.mul_add]
  · rw [adj_append, NProg.tcost_append, g.rev, h.rev]
  · rw [NProg.numMeas_append, h.meas, g.meas]
  · rw [adj_append, NProg.numMeas_append, g.erase, h.erase, Nat.add_comm d a]

theorem Good.earlier {p : NProg} {a : ℕ} (h : Good qs n m p a x y)
    {l : List ℕ} (hl : ∀ q ∈ l, q < n) : readBits y l = readBits x l := by
  unfold readBits
  apply List.map_congr_left
  intro q hq
  exact h.frame q (Or.inl (hl q hq))

theorem Range.join {l r : List ℕ} (h : Range n m l) (g : Range m b r)
    (hn : n ≤ m) (hm : m ≤ b) : Range n b (l ++ r) := by
  refine ⟨List.nodup_append.mpr ⟨h.1, g.1, ?_⟩, ?_⟩
  · intro u hu v hv
    exact ne_of_lt (lt_of_lt_of_le (h.2 u hu).2 (g.2 v hv).1)
  · intro q hq
    rcases List.mem_append.mp hq with hl | hr
    · exact ⟨(h.2 q hl).1, lt_of_lt_of_le (h.2 q hl).2 hm⟩
    · exact ⟨le_trans hn (g.2 q hr).1, (g.2 q hr).2⟩

end Shor.VE2.Native.Wired
