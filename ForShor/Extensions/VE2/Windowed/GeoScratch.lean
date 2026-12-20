import ForShor.Extensions.VE2.Windowed.GeoShape

namespace Shor.VE2.Native.Visit.Geo

variable (d k r A : ℕ)

theorem heap (τ : ℚ) (hA : 0 < A) :
    let e := E d k r A τ
    e.bits.reverse.length = A ∧ Wired.Range (n d k r A) e.next e.bits.reverse ∧
      n d k r A ≤ e.next := by
  let e := E d k r A τ
  have ports : e.bits.length = A ∧ Wired.Range (n d k r A) e.next e.bits :=
    Wired.sparse_ports (src d k r A) τ (w d k r) A (n d k r A) (chunks d k r)
  have h0 : 0 < e.bits.length := ports.1.symm ▸ hA
  have bounds := ports.2.2 _ (List.getElem_mem h0)
  refine ⟨List.length_reverse.trans ports.1, ⟨?_, ?_⟩, bounds.1.trans bounds.2.le⟩
  · exact List.nodup_reverse.mpr ports.2.1
  · intro q hq
    exact ports.2.2 q (List.mem_reverse.mp hq)

theorem scratch (hrk : r ≤ k) (hk : k - 1 ≤ A) (T : List ℕ) (F : ℕ)
    (hlen : T.length = A) (hT : Wired.Range (n d k r A) F T) (hF : n d k r A ≤ F)
    (i : ℕ) (hi : i ≤ d) :
    let x := block d k r A T i
    x.fwd.length = b d k r i - 1 ∧
      Wired.Range (p d k r A (i + 1)) (n d k r A + δ r) x.fwd ∧
      x.rev.length = b d k r i - 1 ∧ Wired.Range (p d k r A (i + 1)) F x.rev := by
  by_cases last : i = d
  · subst i
    simp only [block, b, if_pos rfl]
    have fwd := interval (n d k r A) (δ r)
    have fits : δ r ≤ T.length := by
      unfold δ
      omega
    have sub : (T.take (δ r)).Sublist T := by apply List.take_sublist
    refine ⟨fwd.1, fwd.2, ?_, hT.1.sublist sub, ?_⟩
    · change (T.take (δ r)).length = δ r
      rw [List.length_take, min_eq_left fits]
    · intro q hq
      exact hT.2 q (sub.subset hq)
  · simp only [block, b, if_neg last]
    have endpoint : p d k r A (i + 1) + (k - 1) ≤ n d k r A := by
      calc
        _ ≤ p d k r A (i + 1) + A := Nat.add_le_add_left hk _
        _ = p d k r A (i + 2) := by
          unfold p
          rw [Nat.succ_mul (i + 1) A, Nat.add_assoc]
        _ ≤ n d k r A := Nat.add_le_add_left (Nat.mul_le_mul_right A (show i + 2 ≤ d + 1 by omega)) _
    have fwd := interval (p d k r A (i + 1)) (k - 1)
    have bounded (cap : ℕ) (hc : n d k r A ≤ cap) :
        Wired.Range (p d k r A (i + 1)) cap (I (p d k r A (i + 1)) (k - 1)) := by
      refine ⟨fwd.2.1, ?_⟩
      intro q hq
      have h := fwd.2.2 q hq
      exact ⟨h.1, lt_of_lt_of_le h.2 (endpoint.trans hc)⟩
    exact ⟨fwd.1, bounded _ (Nat.le_add_right _ _), fwd.1, bounded _ hF⟩

end Shor.VE2.Native.Visit.Geo
