import ForShor.Extensions.VE2.Windowed.LowLease
import ForShor.Extensions.VE2.Windowed.Accumulate

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Low
open D4 D4.Interpolation

variable {η : ℝ} {R : RunLayout} {s : Setup η} {i : ℕ}
  (extra : List ℕ) (five : Bool) (b : Model.qs.Basis)

private theorem classicalAdd (x y c : Reg) (h : EncodeY.Layout x y c)
    (w : y.width = 654) : ∀ o ∈ addN x.qubits y.qubits c.qubits, sf_Cl o := by
  obtain ⟨nxy, nc, dis⟩ := List.nodup_append.mp h.distinct
  obtain ⟨nx, ny, xy⟩ := List.nodup_append.mp nxy
  let F := (x.qubits ++ y.qubits ++ c.qubits).sum + 1
  have fx : ∀ q ∈ x.qubits, q < F := fun q hq =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
  have fy : ∀ q ∈ y.qubits, q < F := fun q hq =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
  have fc : ∀ q ∈ c.qubits, q < F := fun q hq =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
  rw [sf_add_addN_eq _ _ _ 652 F (h.equalWidth.trans w) w
    (Nat.succ.inj (h.carries.trans w))]
  exact sf_add_Cl (sf_add_ext_inj _ nx F 0 fx) (sf_add_ext_inj _ ny F 1 fy)
    (sf_add_ext_inj _ nc F 2 fc)
    (sf_add_ext_ne _ _ F 0 1 (by decide) (by decide) (by decide) fx fy xy)
    (sf_add_ext_ne _ _ F 0 2 (by decide) (by decide) (by decide) fx fc
      (fun q hq => dis q (List.mem_append_left _ hq)))
    (sf_add_ext_ne _ _ F 1 2 (by decide) (by decide) (by decide) fy fc
      (fun q hq => dis q (List.mem_append_right _ hq))) 652

private theorem widthY (a : ℕ) : (y a).width = 654 := by
  simp [y, GradQFT.revReg, Reg.interval, Reg.width]

theorem produce (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean (base R s extra) b) :
    let a := base R s extra
    let v := args s five b
    let out := RegEncoding.writeNat (y a) (product v) b
    EncodeY.Runs Model.qs (prog R five a) b out ∧ product v < 2^602 ∧
    ∃ c : Row Receipt.Triple, (rows five).head? = some c ∧
      c.r = (if five then Leaf.rec100 else Leaf.rec0) ∧
      c.z v = bits (product v : ℤ) ∧ c.x v = bits ((v.2.2 : ℤ) % 2^301) ∧
      ∀ j < 654, RegEncoding.bit (a + GeneralLeaf.zWire 654 j) out = c.z v j := by
  intro a v out
  obtain ⟨ws, zero, sep⟩ := ready extra five b hw hm hz
  have bound : product v < 2^602 := by
    unfold product
    calc
      _ ≤ 2^301 * (v.2.1 % 2^301) := Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos _)).le
      _ < 2^301 * 2^301 := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2^(301 + 301) := (Nat.pow_add 2 301 301).symm
      _ = 2^602 := congrArg (fun n : ℕ => (2 : ℕ) ^ n) (by decide : 301 + 301 = 602)
  have fits : product v < 2^654 :=
    Nat.lt_trans bound (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 602 < 654))
  refine ⟨?_, bound, ?_⟩
  · unfold RunLayout.FixedHardware at hw
    have hd : R.data.qubits.length = 2048 := hw.data
    have hb : R.bank.qubits.length = 2^7 * 4096 := hw.bank
    have hn : R.n = 2048 := hw.n
    have run := accumulate_runs Model.qs (load a) (y a) (carry a) (flag a)
      (lhs R five) (rhs R five) 301 301 (if five then v.1 else v.2.1)
      (if five then v.2.1 else v.1) b ws sep
    have mul : (if five then v.1 else v.2.1) % 2^301 *
        ((if five then v.2.1 else v.1) % 2^301) = product v := by
      cases five <;> simp [product, Nat.mul_comm]
    rw [mul, zero, Nat.add_zero, widthY, Nat.mod_eq_of_lt fits] at run
    apply run
    · intro j hj
      cases five
      · change RegEncoding.bit (gq R.data.qubits j) b = _
        rw [hm.data]
        exact sf_bit_gq_toNat s.w.env.data.active b j (by
          rw [Reg.width, ← hm.data, hd] <;> omega)
      · change RegEncoding.bit (gq R.dc j) b = _
        rw [hm.dc]
        exact sf_bit_gq_toNat (s.w.env.data.grow 1).active b j (by
          simp only [Reg.width, ← hm.dc, RunLayout.dc, List.length_append, hd] <;> omega)
    · intro j hj
      cases five
      · change RegEncoding.bit (gq R.L1 j) b = _
        rw [hm.angle]
        exact sf_bit_gq_toNat s.w.L1 b j (by simp [Reg.width, ← hm.angle, RunLayout.L1, hn, hb] <;> omega)
      · change RegEncoding.bit (gq R.L5 j) b = _
        rw [hm.angle5]
        exact sf_bit_gq_toNat s.w.L5 b j (by simp [Reg.width, ← hm.angle5, RunLayout.L5, hn, hb] <;> omega)
  · have port (j : ℕ) (hj : j < 654) : RegEncoding.bit (a + GeneralLeaf.zWire 654 j) out = bits (product v : ℤ) j := by
      have digit : ((↑(product v / 2 ^ j % 2) : ℤ)) = (product v : ℤ) / 2 ^ j % 2 := by
        simp only [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, Int.cast_ofNat_Int]
      have cast_bit (d : ℕ) : decide (d = 1) = decide ((d : ℤ) = 1) := by
        by_cases h : d = 1
        · subst d; rfl
        · have h' : (d : ℤ) ≠ 1 := by omega
          rw [decide_eq_false h, decide_eq_false h']
      rw [← (allocation extra R s).2.2.2 j hj, sf_bit_gq_writeNat _ _ _ _
        (by rw [widthY]; exact hj) (by rw [widthY]; exact fits), bits,
        Nat.testBit_eq_decide_div_mod_eq, ← digit]
      exact cast_bit _
    suffices ∃ c : Row Receipt.Triple, (rows five).head? = some c ∧
        c.r = (if five then Leaf.rec100 else Leaf.rec0) ∧ c.z v = bits (product v : ℤ) ∧
        c.x v = bits ((v.2.2 : ℤ) % 2^301) by
      obtain ⟨c, hc, hr, hZ, hx⟩ := this
      exact ⟨c, hc, hr, hZ, hx, fun j hj => (port j hj).trans (congrFun hZ.symm j)⟩
    generalize v = t
    cases five
    · obtain ⟨c, hc, hr, _, _, _, words⟩ := RunLayout.firstRowWords
      refine ⟨c, hc, hr, ?_, (words t).1⟩
      rw [(words t).2.1, product, mul_comm]
      push_cast
      rfl
    · let u := (Receipt.u5 t).atForm triple7 triple7_0
      let c : Row Receipt.Triple := ⟨Leaf.rec100, by decide,
        fun w => bits (((Receipt.u5 w).atForm triple7 triple7_0).left true),
        fun w => bits (((Receipt.u5 w).atForm triple7 triple7_0).right true)⟩
      refine ⟨c, rfl, rfl, ?_, ?_⟩
      · change bits (triple7.eval triple7_0.form t.1 * triple7.eval triple7_0.form t.2.1) = _
        rw [RunLayout.firstRowLimb, RunLayout.firstRowLimb, product]
        push_cast
        rfl
      · exact congrArg bits (RunLayout.firstRowLimb t.2.2)

theorem undo (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean (base R s extra) b) (d : Model.qs.Basis)
    (hcat : ∀ q ∉ R.cat.qubits, RegEncoding.bit q d = RegEncoding.bit q b) :
    let a := base R s extra
    EncodeY.Runs Model.qs (NProg.adj (prog R five a))
      (RegEncoding.writeNat (y a) (product (args s five b)) d) d := by
  intro a
  have clean : Clean a d := by
    intro q hq
    rw [hcat q (fun e => (allocation extra R s).1 hq
      (by simp [RunLayout.allQubits, e]))]
    exact hz q hq
  have eq : product (args s five d) = product (args s five b) := by
    unfold RunLayout.FixedHardware at hw
    have hn : R.allQubits.Nodup := hw.nodup
    have dis := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).1).1).2.2
    have agree (r : Reg) (sub : ∀ q ∈ r.qubits, q ∈ R.dc ∨ q ∈ R.bank.qubits) :
        RegEncoding.toNat r d = RegEncoding.toNat r b := by
      apply sf_toNat_congr
      intro q hq
      have mem := sub q hq
      exact hcat q (fun e => dis q (by simp only [RunLayout.dc, List.mem_append] at mem ⊢; tauto) q e rfl)
    cases five
    · simp only [product, args, Bool.false_eq_true, if_false, RunLayout.read1,
        agree s.w.L1 (by rw [← hm.angle]; exact fun _ h => Or.inr (List.mem_of_mem_take h)),
        agree s.w.env.data.active (by rw [← hm.data]; exact fun _ h => Or.inl (List.mem_append_left _ h))]
    · simp only [product, args, if_true, RunLayout.read5,
        agree s.w.L5 (by rw [← hm.angle5]; exact fun _ h => Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))),
        agree (s.w.env.data.grow 1).active (by rw [← hm.dc]; exact fun _ h => Or.inl h)]
  rw [← eq]
  refine EncodeY.inverse_runs Model.qs ?_ (produce extra five d hw hm clean).1
  obtain ⟨ws, _, sep⟩ := ready extra five d hw hm clean
  intro o ho
  obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp ho
  obtain ⟨k, hk, hk'⟩ := List.mem_flatMap.mp hj'
  obtain ⟨ab, af, bf, _⟩ := sep j (List.mem_range.mp hj) k (List.mem_range.mp hk)
  simp only [pair, EncodeY.step, List.mem_append, List.mem_singleton] at hk'
  rcases hk' with ((rfl | ((h | h) | h)) | rfl)
  · exact ⟨ab, af, bf⟩
  · exact sf_u3_loadK_cl _ _ _ ws.free.1 o h
  · exact classicalAdd _ _ _ ws.layout (widthY a) o h
  · exact sf_u3_loadK_cl _ _ _ ws.free.1 o h
  · exact ⟨ab, af, bf⟩

#print axioms produce
#print axioms undo

end Shor.VE2.Native.PTPMultiply.Low
