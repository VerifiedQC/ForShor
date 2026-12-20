import ForShor.Extensions.VE2.ChunkLaw
import ForShor.Extensions.VE2.RippleLaw

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.RippleLaw

def port (q : ℕ → ℕ) (i j : ℕ) : Cell :=
  ⟨q (108+i-j), q (226-j), q (228+j)⟩

def high (q : ℕ → ℕ) (i : ℕ) : High := ⟨q (78+i), q (77+i), q 227⟩

def rest (q : ℕ → ℕ) (i : ℕ) : List Cell :=
  (List.range 29).map fun j => port q i (j+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem emitted_eq (q : ℕ → ℕ) (i : ℕ) :
    Fused60.add q i = headProg (q (109+i)) (port q i 0) (rest q i) (some (high q i)) := by
  have e30 : 108+i-30 = 78+i := by omega
  have e31 : 108+i-31 = 77+i := by omega
  have ascending : List.range 29 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] := by decide
  have descending : (List.range 30).reverse =
      [29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] := by decide
  unfold high
  rw [← e30, ← e31]
  simp only [Fused60.add, headProg, rest, ascending, descending, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, ripple, upWith, up, down, sf_add_fwd, sf_add_bwd,
    port, List.take, List.drop, List.cons_append, List.nil_append, Nat.reduceAdd,
    ↓reduceIte] <;> rfl

theorem emitted_result {B : Type*} [RegEncoding B] (q : ℕ → ℕ) (i : ℕ) (x : B)
    (apart : Apart (q (109+i)) (port q i 0 :: rest q i))
    (clean : Clean (port q i 0 :: rest q i) x)
    (hi : Independent (port q i 0) (some (high q i))) :
    Result (q (109+i)) (port q i 0 :: rest q i) x (Fused60.add q i)
      (highPhase x (some (high q i))) := by
  rw [emitted_eq]
  exact rippleHigh _ _ _ _ _ apart clean hi

end Shor.VE2.Native.RippleLaw
