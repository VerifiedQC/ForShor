import ForShor.Extensions.VE2.Windowed.VisitDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf ChunkProgram

variable (source : Source) (τ : ℚ) (wz A n δ bound : ℕ)

theorem visit_static (cap : ℕ) (b : Block) (S : List ℕ)
    (h : Layout source wz A cap b S) :
    Static cap (2 ^ (b.B.length + 1) - 4) (visit source τ wz A b S) := by
  obtain ⟨hp, hc, hw, ha, hd, hm, ht, _⟩ :=
    query_correct (zWire wz b.first) (b.rest.map (zWire wz)) S (R source A b)
      (table τ wz A b.B) h.distinct h.enough
  have len : (zWire wz b.first :: b.rest.map (zWire wz)).length = b.B.length := by
    simp only [Block.B, List.length_cons, List.length_map]
  rw [← len]
  exact ⟨hp, hc, within_mono (fun q hq => h.support q hq) hw, ha, hd, hm, ht⟩

private theorem static_nil (cap : ℕ) : Static cap 0 [] := by
  exact ⟨pure_nil, by simp, within_nil _, rfl, rfl, rfl, rfl⟩

private theorem static_append {cap a d : ℕ} {p r : NProg}
    (hp : Static cap a p) (hr : Static cap d r) : Static cap (a + d) (p ++ r) := by
  refine ⟨pure_append hp.pure hr.pure, ?_, within_append hp.support hr.support,
    ?_, ?_, ?_, ?_⟩
  · intro o ho
    exact (List.mem_append.mp ho).elim (hp.cl o) (hr.cl o)
  · rw [cnt_append, hp.ands, hr.ands]
  · rw [cnt_append, hp.adjs, hr.adjs]
  · rw [NProg.numMeas_append, hp.meas, hr.meas]
  · rw [NProg.tcost_append, hp.tcost, hr.tcost, Nat.mul_add]

theorem passes_static (bs : List Block) (h : Good source wz A n δ bound bs) :
    Static (n + δ) (cost bs) (Q source τ wz A bs) ∧
    Static bound (cost bs) (U source τ wz A bs) := by
  induction bs with
  | nil => exact ⟨static_nil (n + δ), static_nil bound⟩
  | cons b bs ih =>
    rw [Good] at h
    obtain ⟨hf, hu⟩ := ih h.2.2
    rw [cost, Q, U]
    constructor
    · exact static_append (visit_static source τ wz A (n + δ) b b.fwd h.1.forward) hf
    · rw [Nat.add_comm _ (cost bs)]
      exact static_append hu (visit_static source τ wz A bound b b.rev h.1.reverse)

end Shor.VE2.Native.Visit
