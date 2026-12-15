import ForShor.Shared.PhaseProduct.Core

/-! Finite coefficient certificates for homogeneous rows and independently
scaled integer checkpoints. The certificate is checked on limb pairs. -/
namespace PhaseProduct.Rational

abbrev Vector (k : ℕ) := Fin k → ℚ

def eval {k : ℕ} (a x : Vector k) : ℚ := ∑ j, a j * x j

def homogeneous (p q : ℤ) (k : ℕ) : Vector k :=
  fun j => (p : ℚ) ^ j.val * (q : ℚ) ^ (k - 1 - j.val)

def radix (B : ℤ) (k : ℕ) : Vector k := fun j => (B : ℚ) ^ j.val

def Certificate {k m n : ℕ} (a : Vector k) (b : Vector m)
    (u : Fin n → Vector k) (v : Fin n → Vector m)
    (gamma : Vector n) : Prop :=
  ∀ j l, ∑ i, gamma i * u i j * v i l = a j * b l

private theorem expand {k m : ℕ} (c : ℚ) (a : Vector k) (b : Vector m) (x : Vector k) (z : Vector m) :
    c * eval a x * eval b z =
    ∑ j, ∑ l, (c * a j * b l) * (x j * z l) := by
  unfold eval
  conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem bilinear {k m n : ℕ} {a : Vector k} {b : Vector m}
    {u : Fin n → Vector k} {v : Fin n → Vector m}
    {gamma : Vector n} (cert : Certificate a b u v gamma) (x : Vector k) (z : Vector m) :
    ∑ i, gamma i * eval (u i) x * eval (v i) z = eval a x * eval b z := by
  simp_rw [expand]
  calc
    _ = ∑ j, ∑ i, ∑ l, (gamma i * u i j * v i l) * (x j * z l) := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, (gamma i * u i j * v i l) * (x j * z l) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ j, ∑ l, (a j * b l) * (x j * z l) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_mul, cert j l]
    _ = _ := by simpa using (expand 1 a b x z).symm

def adjusted (gamma sx sz : ℚ) : ℚ := gamma / (sx * sz)

theorem adjust_exact (phi gamma sx sz x z : ℚ) (hx : sx ≠ 0) (hz : sz ≠ 0) :
    (phi * adjusted gamma sx sz) * (sx * x) * (sz * z) = phi * (gamma * x * z) := by
  unfold adjusted
  field_simp [hx, hz]

structure Data (s : Slot) (k m n : ℕ) where
  targetX : Vector k
  targetZ : Vector m
  rowX : Fin n → Vector k
  rowZ : Fin n → Vector m
  gamma : Vector n
  cert : Certificate targetX targetZ rowX rowZ gamma
  sx : Vector n
  sz : Vector n
  sx_ne : ∀ i, sx i ≠ 0
  sz_ne : ∀ i, sz i ≠ 0
  child : Fin n → Slot
  x : Bits s.left → Vector k
  z : Bits s.right → Vector m
  args : (i : Fin n) → Input s → Input (child i)
  leftSplit : ∀ a, (decode s.left a : ℚ) = eval targetX (x a)
  rightSplit : ∀ b, (decode s.right b : ℚ) = eval targetZ (z b)
  leftRow : ∀ i v, (decode (child i).left (args i v).x : ℚ) = sx i * eval (rowX i) (x v.x)
  rightRow : ∀ i v, (decode (child i).right (args i v).z : ℚ) = sz i * eval (rowZ i) (z v.z)
  controls : ∀ i v, enabled (child i) (args i v) = enabled s v
  scales : ∀ i, (child i).scale = s.scale * adjusted (gamma i) (sx i) (sz i)

def Data.family {s : Slot} {k m n : ℕ} (d : Data s k m n) : Family s where
  arity := n
  child := d.child
  run f v := ∑ i, f i (d.args i v)
  correct f h := by
    funext v
    simp only [h, spec, d.leftRow, d.rightRow, d.controls, d.scales, d.leftSplit, d.rightSplit]
    rw [mul_assoc (enabled s v * s.scale), ← bilinear d.cert, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← adjust_exact (enabled s v * s.scale) _ _ _ _ _ (d.sx_ne i) (d.sz_ne i)]
    ring

end PhaseProduct.Rational
