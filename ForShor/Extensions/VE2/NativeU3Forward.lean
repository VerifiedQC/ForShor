import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.ForwardCoh
import ForShor.Extensions.VE2.LoweredPureOps

/-! Zero targets at forward ANDs in the native arithmetic routines. `CohOK` checks
computes; the separate `AndOK` proofs in NativeU3 justify crossing measured adjoints. -/

open Shor Shor.W1

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem no_compute (p : NProg) (φ : qs.State)
    (h : ∀ o ∈ p, ∀ a b t v w, o ≠ .and a b t v w) : CohOK p φ := by
  induction p generalizing φ with
  | nil => trivial
  | cons o p ih =>
    refine ⟨?_, ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩
    cases o with
    | and a b t v w => exact absurd rfl (h _ List.mem_cons_self a b t v w)
    | _ => trivial

/-- Run the forward sweep in order. Earlier blocks do not even mention the next target. -/
private theorem sweep (f : ℕ → NProg) (t : ℕ → ℕ) (n : ℕ)
    (cl : ∀ i < n, ∀ o ∈ f i, sf_Cl o)
    (fresh : ∀ i < n, ∀ j < i, t i ∉ (f j).flatMap NOp.qubits)
    (step : ∀ i < n, ∀ y : qs.Basis, RegEncoding.bit (t i) y = false → CohOK (f i) (qs.ket y))
    (x : qs.Basis) (hz : ∀ i < n, RegEncoding.bit (t i) x = false) :
    CohOK ((List.range n).flatMap f) (qs.ket x) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, coh_append]
    refine ⟨ih (fun i hi => cl i (by omega)) (fun i hi => fresh i (by omega))
      (fun i hi => step i (by omega)) (fun i hi => hz i (by omega)), ?_⟩
    have hp : ∀ o ∈ (List.range k).flatMap f, sf_Cl o := by
      intro o ho
      obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp ho
      exact cl i (Nat.lt_succ_of_lt (List.mem_range.mp hi)) o hi'
    rw [sf_coh_ket _ hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply step k (by omega)
    rw [sf_bit_runB, sf_runF_of_not_mem]
    · exact hz k (by omega)
    · intro h
      obtain ⟨o, ho, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp ho
      exact fresh k (by omega) j (List.mem_range.mp hj) (List.mem_flatMap.mpr ⟨o, hj', ht⟩)

private theorem add_sweep (A B C : ℕ → ℕ) (m : ℕ)
    (ab : ∀ i ≤ m, A i ≠ B i) (ac : ∀ i ≤ m, ∀ j ≤ m, A i ≠ C j)
    (bc : ∀ i ≤ m, ∀ j ≤ m, B i ≠ C j) (cc : ∀ i ≤ m, ∀ j < i, C i ≠ C j)
    (x : qs.Basis) (hz : ∀ i ≤ m, RegEncoding.bit (C i) x = false) :
    CohOK (sf_add_P A B C m) (qs.ket x) := by
  unfold sf_add_P
  simp only [coh_append]
  have h0 : sf_Cl (.and (A 0) (B 0) (C 0) true true) :=
    ⟨ab 0 (by omega), ac 0 (by omega) 0 (by omega), bc 0 (by omega) 0 (by omega)⟩
  refine ⟨⟨⟨⟨⟨⟨h0.1, h0.2.1, h0.2.2, CleanClosure.ket x (hz 0 (by omega))⟩, trivial⟩,
    ?_⟩, ⟨trivial, trivial, trivial⟩⟩, no_compute _ _ ?_⟩, ⟨trivial, trivial, trivial⟩⟩
  · rw [sf_coh_ket [.and (A 0) (B 0) (C 0) true true] (by simpa using h0)]
    refine sweep (sf_add_fwd A B C) (fun i => C (i + 1)) m ?_ ?_ ?_ _ ?_
    · intro i hi
      simp [sf_add_fwd, sf_Cl, ab (i+1) hi, ac (i+1) hi (i+1) hi, bc (i+1) hi (i+1) hi,
        (ac (i+1) hi i hi.le).symm, (bc (i+1) hi i hi.le).symm, (cc (i+1) hi i (by omega)).symm]
    · intro i hi j hj
      simp [sf_add_fwd, NOp.qubits, cc (i+1) hi j (by omega), cc (i+1) hi (j+1) (by omega),
        (ac (j+1) (by omega) (i+1) hi).symm, (bc (j+1) (by omega) (i+1) hi).symm]
    · intro i hi y hy
      have h1 : sf_Cl (.cx (C i) (A (i+1))) := (ac (i+1) hi i hi.le).symm
      have h2 : sf_Cl (.cx (C i) (B (i+1))) := (bc (i+1) hi i hi.le).symm
      refine ⟨trivial, trivial, ⟨ab (i+1) hi, ac (i+1) hi (i+1) hi, bc (i+1) hi (i+1) hi, ?_⟩,
        trivial, trivial⟩
      rw [sf_coh_ket_op _ h1, sf_coh_ket_op _ h2]
      exact CleanClosure.ket _ (by simp [Function.update_apply, (ac (i+1) hi (i+1) hi).symm,
        (bc (i+1) hi (i+1) hi).symm, hy])
    · intro i hi
      simp [cc (i+1) hi 0 (by omega), hz (i+1) hi]
  · intro o ho a b t v w he
    subst o
    simp [sf_add_bwd] at ho

theorem coh_addN (a b c : Reg) (hab : a.width = b.width) (hb : 1 ≤ b.width)
    (hc : c.width + 1 = b.width) (hd : (a.qubits ++ b.qubits ++ c.qubits).Nodup)
    (x : qs.Basis) (hz : RegEncoding.toNat c x = 0) :
    CohOK (addN a.qubits b.qubits c.qubits) (qs.ket x) := by
  simp only [sf_width] at hab hb hc
  by_cases hw : b.qubits.length = 1
  · simp [addN, hw, CohOK]
  obtain ⟨m, hm⟩ : ∃ m, b.qubits.length = m + 2 := ⟨b.qubits.length - 2, by omega⟩
  rw [List.nodup_append, List.nodup_append] at hd
  obtain ⟨⟨-, -, dab⟩, nc, dc⟩ := hd
  have hA : ∀ i ≤ m, gq a.qubits i ∈ a.qubits := fun i hi => sf_gq_mem _ _ (by omega)
  have hB : ∀ i ≤ m, gq b.qubits i ∈ b.qubits := fun i hi => sf_gq_mem _ _ (by omega)
  have hC : ∀ i ≤ m, gq c.qubits i ∈ c.qubits := fun i hi => sf_gq_mem _ _ (by omega)
  have he : addN a.qubits b.qubits c.qubits =
      sf_add_P (gq a.qubits) (gq b.qubits) (gq c.qubits) m := by
    simp only [addN, hm, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ite_false]
    rfl
  rw [he]
  exact add_sweep _ _ _ m (fun i hi => dab _ (hA i hi) _ (hB i hi))
    (fun i hi j hj => dc _ (List.mem_append_left _ (hA i hi)) _ (hC j hj))
    (fun i hi j hj => dc _ (List.mem_append_right _ (hB i hi)) _ (hC j hj))
    (fun i hi j hj e => hj.ne' ((sf_gq_inj _ nc i j (by omega) (by omega)).mp e))
    x (fun i hi => (sf_toNat_eq_zero_iff c x).mp hz _ (hC i hi))

/-- Only the temporary bits have to start at zero for the forward obligation.
The equality bit is required clean by the separate functional/adjoint theorem. -/
theorem coh_ltConstN (xr an : Reg) (N tgt eq : ℕ) (hw : an.width = xr.width)
    (hd : (xr.qubits ++ an.qubits ++ [tgt, eq]).Nodup)
    (x : qs.Basis) (hz : RegEncoding.toNat an x = 0) :
    CohOK (ltConstN xr.qubits N tgt eq an.qubits) (qs.ket x) := by
  by_cases hN : 2 ^ xr.qubits.length ≤ N
  · simp [ltConstN, hN, CohOK]
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.nodup_nil, and_true] at hd
  obtain ⟨⟨-, na, da⟩, -, out⟩ := hd
  have wa : an.qubits.length = xr.qubits.length := hw
  let q := gq xr.qubits.reverse
  let a := gq an.qubits
  let bit := fun i => N.testBit (xr.qubits.length - 1 - i)
  have qm : ∀ i < xr.qubits.length, q i ∈ xr.qubits := fun i hi =>
    List.mem_reverse.mp (sf_gq_mem _ _ (by simpa using hi))
  have am : ∀ i < xr.qubits.length, a i ∈ an.qubits := fun i hi => sf_gq_mem _ _ (by omega)
  have qe : ∀ i < xr.qubits.length, q i ≠ eq := fun i hi => out _ (Or.inl (qm i hi)) _ (Or.inr rfl)
  have atgt : ∀ i < xr.qubits.length, a i ≠ tgt := fun i hi => out _ (Or.inr (am i hi)) _ (Or.inl rfl)
  have ae : ∀ i < xr.qubits.length, a i ≠ eq := fun i hi => out _ (Or.inr (am i hi)) _ (Or.inr rfl)
  have qa : ∀ i < xr.qubits.length, ∀ j < xr.qubits.length, q i ≠ a j :=
    fun i hi j hj => da _ (qm i hi) _ (am j hj)
  have he : ltConstN xr.qubits N tgt eq an.qubits = [NOp.x eq] ++
      sf_lt_P tgt eq q a bit (List.range xr.qubits.length) ++ [NOp.x eq] := by
    simp only [ltConstN, ite_eq_right hN]; rfl
  rw [he, coh_append, coh_append, sf_lt_P, coh_append]
  refine ⟨⟨⟨trivial, trivial⟩, ?_, no_compute _ _ ?_⟩, ⟨trivial, trivial⟩⟩
  · rw [sf_coh_ket [.x eq] (by simp [sf_Cl])]
    refine sweep _ a _ ?_ ?_ ?_ _ ?_
    · intro i hi
      cases bit i <;> simp [ltFwd, sf_Cl, qe i hi, qa i hi i hi, ae i hi, (ae i hi).symm, atgt i hi]
    · intro i hi j hj
      have h : a i ≠ a j := fun e => hj.ne' ((sf_gq_inj _ na i j (by omega) (by omega)).mp e)
      cases bit j <;> simp [ltFwd, NOp.qubits, h, ae i hi, atgt i hi, (qa j (by omega) i hi).symm]
    · intro i hi y hy
      cases bit i
      · exact ⟨⟨qe i hi, qa i hi i hi, (ae i hi).symm, CleanClosure.ket y hy⟩, trivial, trivial⟩
      · refine ⟨trivial, ⟨qe i hi, qa i hi i hi, (ae i hi).symm, ?_⟩, trivial, trivial, trivial⟩
        rw [sf_coh_ket_op _ (show sf_Cl (.x (q i)) from trivial)]
        exact CleanClosure.ket _ (by simp [(qa i hi i hi).symm, hy])
    · intro i hi
      have h := (sf_toNat_eq_zero_iff an x).mp hz (a i) (am i hi)
      simp [ae i hi, h]
  · intro o ho u v t r s e
    subst o
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp (List.mem_reverse.mp ho)
    cases h : bit i <;> simp [h, ltAdj] at hi

private theorem coh_load (flag : ℕ) (R : List ℕ) (k : ℕ) (φ : qs.State) :
    CohOK (loadK flag R k) φ := by
  apply no_compute
  intro o ho a b t v w e
  subst o
  simp [loadK] at ho

/-- The comparator restores the helpers before the controlled load. In particular,
the final comparison temporary is available as the low carry even for `n = 1`. -/
theorem coh_u3N (n N : ℕ) (dc H : Reg) (flag : ℕ) (hn : 1 ≤ n) (hdc : dc.width = n + 1)
    (hH : H.width = 2 * n + 1) (hnd : (dc.qubits ++ H.qubits ++ [flag]).Nodup)
    (x : qs.Basis) (hH0 : RegEncoding.toNat H x = 0) :
    CohOK (u3N n N dc.qubits flag H.qubits) (qs.ket x) := by
  obtain ⟨Hq, hHnd⟩ := H
  obtain _ | ⟨h0, T⟩ := Hq
  · simp [Reg.width] at hH
  have hT : T.length = 2 * n := by simp [Reg.width] at hH; omega
  have hHz : ∀ q ∈ h0 :: T, RegEncoding.bit q x = false :=
    (sf_toNat_eq_zero_iff _ x).1 hH0
  set D := dc.qubits
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, ne_eq] at hnd
  obtain ⟨⟨hD, ⟨h0T, hTn⟩, hDH⟩, -, hfl⟩ := hnd
  have hh0D : h0 ∉ D := fun h => hDH h0 h h0 (Or.inl rfl) rfl
  have hTD : ∀ q ∈ T, q ∉ D := fun q hq h => hDH q h q (Or.inr hq) rfl
  have hfD : flag ∉ D := fun h => hfl flag (Or.inl h) flag rfl rfl
  have hfh0 : flag ≠ h0 := fun h => hfl flag (Or.inr (Or.inl h)) flag rfl rfl
  have hfT : flag ∉ T := fun h => hfl flag (Or.inr (Or.inr h)) flag rfl rfl
  -- registers
  set anL := T.take (n + 1) with hanL
  have hanT : ∀ q ∈ anL, q ∈ T := fun q hq => List.mem_of_mem_take hq
  let anR : Reg := ⟨anL, hTn.sublist (List.take_sublist _ _)⟩
  set kreg := (h0 :: T).take (n + 1) with hkreg
  set car := ((h0 :: T).drop (n + 1)).take n with hcar
  have hkc : (kreg ++ car).Nodup := by
    have : kreg ++ car <+ h0 :: T := by
      have := List.take_append_drop (n + 1) (h0 :: T)
      conv_rhs => rw [← this]
      exact List.Sublist.append_left (List.take_sublist _ _) _
    exact this.nodup (List.nodup_cons.2 ⟨h0T, hTn⟩)
  have hkH : ∀ q ∈ kreg, q ∈ h0 :: T := fun q hq => List.mem_of_mem_take hq
  have hcH : ∀ q ∈ car, q ∈ h0 :: T := fun q hq =>
    List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hkn : kreg.Nodup := (List.nodup_append.1 hkc).1
  have hcn : car.Nodup := (List.nodup_append.1 hkc).2.1
  have hkcd : ∀ a ∈ kreg, ∀ b ∈ car, a ≠ b := (List.nodup_append.1 hkc).2.2
  let kR : Reg := ⟨kreg, hkn⟩
  let cR : Reg := ⟨car, hcn⟩
  have hkw : kR.width = n + 1 := by
    show kreg.length = n + 1; simp [hkreg, hT]; omega
  have hcw : cR.width = n := by
    show car.length = n; simp [hcar, hT]; omega
  have hHD : ∀ q ∈ h0 :: T, q ∉ D := by
    intro q hq; rcases List.mem_cons.1 hq with rfl | hq
    · exact hh0D
    · exact hTD q hq
  have hHf : ∀ q ∈ h0 :: T, q ≠ flag := by
    intro q hq; rcases List.mem_cons.1 hq with rfl | hq
    · exact fun h => hfh0 h.symm
    · exact fun h => hfT (h ▸ hq)
  set k := (2 ^ (n + 1) - N % 2 ^ (n + 1)) % 2 ^ (n + 1)
  have hP : u3N n N D flag (h0 :: T) =
      (((ltConstN D N flag h0 anL ++ [NOp.x flag]) ++ loadK flag kreg k) ++ addN kreg D car) ++
        loadK flag kreg k := rfl
  have wan : anR.width = dc.width := by
    show anL.length = dc.qubits.length
    simp [hanL, hT, ← sf_width, hdc]; omega
  have ndan : (dc.qubits ++ anR.qubits ++ [flag, h0]).Nodup := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, ne_eq]
    refine ⟨⟨hD, anR.nodup, fun q hq r hr h => hTD r (hanT r hr) (h ▸ hq)⟩, ⟨hfh0, not_false⟩, ?_⟩
    rintro q (hq | hq) r (rfl | rfl) rfl
    · exact hfD hq
    · exact hh0D hq
    · exact hfT (hanT _ hq)
    · exact h0T (hanT _ hq)
  have zan : RegEncoding.toNat anR x = 0 :=
    (sf_toNat_eq_zero_iff _ x).2 fun q hq => hHz q (List.mem_cons_of_mem _ (hanT q hq))
  have hlt := sf_LtConstKet qs dc anR N flag h0 wan ndan x zan (hHz h0 List.mem_cons_self)
  set x1 := RegEncoding.writeNat (qubitReg flag)
    (if (RegEncoding.bit flag x != decide (RegEncoding.toNat dc x < N)) then 1 else 0) x with hx1
  have hlt1 : LowerGateClass.evalL (NProg.coh (ltConstN D N flag h0 anL)) (qs.ket x) = qs.ket x1 := hlt.1
  set x2 := sf_runB [NOp.x flag] x1
  have hclK : ∀ o ∈ loadK flag kreg k, sf_Cl o :=
    sf_u3_loadK_cl flag kreg k (fun h => hHf flag (hkH flag h) rfl)
  have hfk : flag ∉ kreg := fun h => hHf flag (hkH flag h) rfl
  set x3 := sf_runB (loadK flag kreg k) x2
  have hc3 : RegEncoding.toNat cR x3 = 0 := by
    apply (sf_toNat_eq_zero_iff cR x3).mpr
    intro q hq
    have hq' : q ∈ car := hq
    have hqk : q ∉ kreg := fun h => hkcd q h q hq' rfl
    have hqf := hHf q (hcH q hq')
    rw [show x3 = sf_runB (loadK flag kreg k) x2 from rfl, sf_bit_runB,
      sf_u3_runF_loadK flag kreg k hkn hfk]
    have hx : RegEncoding.bit q x1 = RegEncoding.bit q x := by
      rw [hx1, sf_bit_wq, ite_eq_right hqf]
    simp [hqk, x2, hqf, hx, hHz q (hcH q hq')]
  have hclX : ∀ o ∈ [NOp.x flag], sf_Cl o := by simp [sf_Cl]
  rw [hP]
  simp only [coh_append, sf_coh_append]
  refine ⟨⟨⟨⟨coh_ltConstN dc anR N flag h0 wan ndan x zan, ⟨trivial, trivial⟩⟩,
    coh_load _ _ _ _⟩, ?_⟩, coh_load _ _ _ _⟩
  rw [hlt1, sf_coh_ket _ hclX, sf_coh_ket _ hclK]
  exact coh_addN kR dc cR (by rw [hkw, hdc]) (by rw [hdc]; exact Nat.le_add_left _ _)
    (by rw [hcw, hdc])
    (by
      show (kreg ++ D ++ car).Nodup
      simp only [List.nodup_append, List.mem_append, ne_eq]
      refine ⟨⟨hkn, hD, fun q hq r hr h => hHD q (hkH q hq) (h ▸ hr)⟩, hcn, ?_⟩
      rintro q (hq | hq) r hr rfl
      · exact hkcd q hq q hr rfl
      · exact hHD q (hcH q hr) hq)
    x3 hc3

variable [MeasureClass qs]

private theorem measured_init (p : NProg) (hp : p.Pure) {φ : qs.State}
    (ha : AndOK p φ) (hc : CohOK p φ) : OK p (MState.init φ) := by
  apply of_pure p hp (k := 0)
  · intro r hr; cases r <;> simp_all [MState.init]
  · intro r; cases r with
    | nil => exact ha
    | cons => exact andOK_zero_of p ha
  · intro r; cases r with
    | nil => exact hc
    | cons => exact coh_zero p hc

/-- Forward checks on every measured prefix, on the original `AddKet` domain. -/
theorem ok_addN (a b c : Reg) (hab : a.width = b.width) (hb : 1 ≤ b.width)
    (hc : c.width + 1 = b.width) (hd : (a.qubits ++ b.qubits ++ c.qubits).Nodup)
    (x : qs.Basis) (hz : RegEncoding.toNat c x = 0) :
    OK (addN a.qubits b.qubits c.qubits) (MState.init (qs.ket x)) :=
  measured_init _ (pure_addN _ _ _) (sf_AddKet qs a b c hab hb hc hd x hz).2
    (coh_addN a b c hab hb hc hd x hz)

theorem ok_ltConstN (xr an : Reg) (N tgt eq : ℕ) (hw : an.width = xr.width)
    (hd : (xr.qubits ++ an.qubits ++ [tgt, eq]).Nodup)
    (x : qs.Basis) (hz : RegEncoding.toNat an x = 0) (he : RegEncoding.bit eq x = false) :
    OK (ltConstN xr.qubits N tgt eq an.qubits) (MState.init (qs.ket x)) :=
  measured_init _ (pure_ltConstN _ _ _ _ _) (sf_LtConstKet qs xr an N tgt eq hw hd x hz he).2
    (coh_ltConstN xr an N tgt eq hw hd x hz)

theorem ok_u3N (n N : ℕ) (dc H : Reg) (flag : ℕ) (hn : 1 ≤ n) (hdc : dc.width = n + 1)
    (hH : H.width = 2 * n + 1) (hN : N < 2 ^ (n + 1))
    (hd : (dc.qubits ++ H.qubits ++ [flag]).Nodup)
    (x : qs.Basis) (hf : RegEncoding.bit flag x = false) (hz : RegEncoding.toNat H x = 0) :
    OK (u3N n N dc.qubits flag H.qubits) (MState.init (qs.ket x)) :=
  measured_init _ (pure_u3N _ _ _ _ _) (sf_NativeU3Ket qs n N dc H flag hn hdc hH hN hd x hf hz).2
    (coh_u3N n N dc H flag hn hdc hH hd x hz)

end Shor.VE2.Native.Forward
