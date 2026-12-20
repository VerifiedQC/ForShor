import ForShor.Extensions.VE2.WireSpan

namespace Shor.VE2.Native.Fused60

-- Local ports of the archived 258-wire definition 22. The ripple is
-- little-endian; the top Z,S,T factors are charged in emitted order.
def add (q : ℕ → ℕ) (i : ℕ) : NProg :=
  let a := fun d => if d = 32 then q 227 else q (108+i-d)
  let b := fun d => q (226-d)
  let carry := fun d => if d = 0 then q (109+i) else q (227+d)
  let up := fun d => [NOp.cx (carry d) (a d), .cx (carry d) (b d),
    .and (a d) (b d) (carry (d+1)) true true, .cx (carry d) (carry (d+1))]
  let down := fun d => [NOp.cx (carry d) (carry (d+1)),
    .andAdj (a d) (b d) (carry (d+1)) true true,
    .cx (carry d) (a d), .cx (a d) (b d)]
  [.cx (carry 0) (a 0), .rot (a 30) 3 false, .rot (a 31) 2 false, .rot (a 32) 1 false,
    .cx (carry 0) (b 0), .and (a 0) (b 0) (carry 1) true true, .cx (carry 0) (carry 1)] ++
    (List.range 29).flatMap (fun j => up (j+1)) ++ [.rot (carry 30) 3 false] ++
    (List.range 30).reverse.flatMap down

def invert (q : ℕ → ℕ) (i : ℕ) (correction : Bool) : NProg :=
  let wires := ((List.range 32).map (fun d => q (108+i-d))) ++ [q 227,q (109+i)]
  let control := q (76-i)
  let sign : NProg := if i = 76 then [] else [.x control]
  if correction then wires.map NOp.x else sign ++ wires.map (NOp.cx control) ++ sign

def row (q : ℕ → ℕ) (i : ℕ) (correction : Bool) : NProg :=
  invert q i correction ++ add q i ++ invert q i correction

def body (q : ℕ → ℕ) : NProg :=
  (List.range 77).flatMap (fun i => row q i false) ++ row q 0 true ++
    (List.range 76).map (fun i => NOp.rot (q (77+i)) 1 false)

def heap := Wired.compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77

-- Keep the proved heap placement. Place x and the catalyst after its
-- allocated block; y is the existing LSB-first output, viewed in reverse.
def place (ys : List ℕ) (j : ℕ) : ℕ :=
  if j < 77 then 8996+j else if j < 194 then ys.getD (193-j) 0 else 9073+(j-194)

def leaf : NProg := heap.prog ++ body (place heap.bits) ++ NProg.adj heap.prog

end Shor.VE2.Native.Fused60
