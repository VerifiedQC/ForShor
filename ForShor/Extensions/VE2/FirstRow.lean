import ForShor.Extensions.VE2.D4Words

namespace Shor.VE2.Native.RunLayout
open D4 D4.Interpolation Leaf

theorem firstRowLimb (n : ℤ) :
    triple7.eval triple7_0.form n = n % 2^301 := by
  change (∑ i : Fin 7, triple7.digit n i * coeff triple7_0.form i) = n % 2^301
  rw [Finset.sum_eq_single (0 : Fin 7)]
  · rw [show coeff triple7_0.form (0 : Fin 7) = 1 from rfl, mul_one]
    change (n / ((2 : ℤ)^301)^0) % 2^301 = n % 2^301
    rw [pow_zero, Int.ediv_one]
  · intro i _ hi
    have off : ∀ j : Fin 7, j ≠ 0 → coeff triple7_0.form j = 0 := by decide +kernel
    rw [off i hi, mul_zero]
  · simp

theorem firstRowWords :
    ∃ c : Row Receipt.Triple,
      (Tree.rows true 3 tree1 Receipt.u1).head? = some c ∧
      c.r = rec0 ∧ c.r.role = 1 ∧ c.r.wx = 327 ∧ c.r.wz = 654 ∧
      ∀ v : Receipt.Triple,
        let x := (v.2.2 : ℤ) % 2^301
        let z := ((v.2.1 : ℤ) % 2^301) * ((v.1 : ℤ) % 2^301)
        c.x v = bits x ∧ c.z v = bits z ∧
        sval c.r.wx (c.x v) = x ∧ sval c.r.wz (c.z v) = z := by
  let args := fun v => (Receipt.u1 v).atForm triple7 triple7_0
  let c : Row Receipt.Triple := ⟨rec0, by decide,
    fun v => bits ((args v).left true), fun v => bits ((args v).right true)⟩
  -- The first edge emits a singleton before the remaining subtrees.
  refine ⟨c, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro v
  have hx : c.x v = bits ((v.2.2 : ℤ) % 2^301) := by
    change bits (triple7.eval triple7_0.form (v.2.2 : ℤ)) = _
    rw [firstRowLimb]
  have hz : c.z v = bits (((v.2.1 : ℤ) % 2^301) * ((v.1 : ℤ) % 2^301)) := by
    change bits (triple7.eval triple7_0.form (v.2.1 : ℤ) *
      triple7.eval triple7_0.form (v.1 : ℤ)) = _
    rw [firstRowLimb, firstRowLimb]
  have limbFits (n : ℤ) : Fits 327 (n % 2^301) := by
    have h : 0 < (2 : ℤ)^301 := by positivity
    exact ⟨le_trans (by decide : -(2 : ℤ)^326 ≤ 0) (Int.emod_nonneg n h.ne'),
      lt_trans (Int.emod_lt_of_pos n h) (by decide : (2 : ℤ)^301 < 2^326)⟩
  refine ⟨hx, hz, ?_, ?_⟩
  · rw [hx]
    exact sval_bits (w := 327) (by decide) (limbFits v.2.2)
  · rw [hz]
    exact sval_bits (w := 654) (by decide)
      (fits_product (w := 327) (by decide) (limbFits v.2.1) (limbFits v.1))

theorem firstRow {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    (hn : s.w.env.N = ifN) (hd : s.w.env.data.active.width = 2048)
    (hw : s.w.env.work.active.width = 2106) :
    let rows := (selectedArithmetic s qs hn hd hw).u1.rows
    Receipt.Matches Receipt.book1 Receipt.u1 tree1 rows ∧
    ∃ c : Row Receipt.Triple,
      rows.head? = some c ∧ c.r = rec0 ∧ c.r.role = 1 ∧ c.r.wx = 327 ∧ c.r.wz = 654 ∧
      ∀ b : qs.Basis,
        let v := read1 s b
        let lookup : ℤ := RegEncoding.toNat s.w.L1 b
        let data : ℤ := RegEncoding.toNat s.w.env.data.active b
        let work : ℤ := RegEncoding.toNat s.workR b
        let x := work % 2^301
        let z := (data % 2^301) * (lookup % 2^301)
        Receipt.u1 v = ⟨data, lookup, work⟩ ∧
        c.x v = bits x ∧ c.z v = bits z ∧
        sval c.r.wx (c.x v) = x ∧ sval c.r.wz (c.z v) = z := by
  obtain ⟨c, head, record, role, wx, wz, words⟩ := firstRowWords
  refine ⟨Receipt.words1, c, head, record, role, wx, wz, ?_⟩
  intro b
  exact ⟨rfl, words (read1 s b)⟩

theorem firstRowHighBit :
    let v : Receipt.Triple := (2^300, 2^300 + 1, 7)
    ∃ c : Row Receipt.Triple,
      (Tree.rows true 3 tree1 Receipt.u1).head? = some c ∧ c.r = rec0 ∧
      c.r.wx ≤ 600 ∧ 600 < c.r.wz ∧
      sval c.r.wz (c.z v) = 2^600 + 2^300 ∧
      c.z v 600 = true ∧ bits (sval c.r.wz (c.z v) % 2^327) 600 = false := by
  intro v
  obtain ⟨c, head, record, _, wx, wz, words⟩ := firstRowWords
  obtain ⟨_, hz, _, decoded⟩ := words v
  have product : ((v.2.1 : ℤ) % 2^301) * ((v.1 : ℤ) % 2^301) = 2^600 + 2^300 := by
    dsimp only [v]
    decide +kernel
  rw [product] at hz decoded
  refine ⟨c, head, record, ?_, ?_, decoded, ?_, ?_⟩
  · rw [wx]
    decide
  · rw [wz]
    decide
  · exact (congrFun hz 600).trans (by decide +kernel)
  · exact (congrArg (fun z : ℤ => bits (z % 2^327) 600) decoded).trans (by decide +kernel)

end Shor.VE2.Native.RunLayout
