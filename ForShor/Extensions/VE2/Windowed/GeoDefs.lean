import ForShor.Extensions.VE2.Windowed.VisitDefs

namespace Shor.VE2.Native.Visit.Geo

noncomputable section

def w (d k r : ℕ) := d * k + r
def p (d k r A i : ℕ) := w d k r + i * A
def n (d k r A : ℕ) := p d k r A (d + 1)
def δ (r : ℕ) := r - 1

def I (a l : ℕ) := (List.range l).map (a + ·)
def b (d k r i : ℕ) := if i = d then r else k
def B (d k r i : ℕ) := I (i * k) (b d k r i)
def chunks (d k r : ℕ) := (List.range (d + 1)).map (B d k r)

def src (d k r A : ℕ) : Source := fun xs j =>
  p d k r A (xs.headD 0 / k) + (A - 1 - j)

def E (d k r A : ℕ) (τ : ℚ) : Wired.Heap :=
  Wired.compileSparse (src d k r A) τ (w d k r) A (n d k r A) (chunks d k r)

def block (d k r A : ℕ) (T : List ℕ) (i : ℕ) : Block :=
  let f := I (p d k r A (i + 1)) (b d k r i - 1)
  { first := i * k
    rest := I (i * k + 1) (b d k r i - 1)
    fwd := f
    rev := if i = d then T.take (δ r) else f }

def bs (d k r A : ℕ) (T : List ℕ) :=
  (List.range (d + 1)).map (block d k r A T)

def H (d k r A : ℕ) (τ : ℚ) : Wired.Heap :=
  SparseJoin.joined (src d k r A) τ (w d k r) A (n d k r A) (chunks d k r)
    (Q (src d k r A) τ (w d k r) A (bs d k r A (E d k r A τ).bits.reverse))

def c (l : ℕ) : ℕ := 2 ^ (l + 1) - 4

end
end Shor.VE2.Native.Visit.Geo
